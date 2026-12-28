#!/usr/bin/env bash
# Installs Matchmark from a release on GitHub, and the Lean version that it needs.
#
#   curl -sSfL https://raw.githubusercontent.com/Runitupshawty/matchmark/main/tools/install.sh | bash
#
# These environment variables change what it does:
#
#   MATCHMARK_PREFIX    where it goes: bin/matchmark and lib/matchmark/ (~/.local)
#   MATCHMARK_VERSION   which release, such as 0.2.0 (the latest)
#   MATCHMARK_DOWNLOAD  the address of a folder with the files of a release, instead of GitHub
#   ELAN_HOME           where elan keeps Lean (~/.elan)
#
# Nothing is installed unless the checksum of the download is right. Shell settings are not changed.
set -euo pipefail

die() {
  echo "install.sh: $*" >&2
  exit 1
}

fetch() { # fetch ADDRESS FILE
  curl -fsSL --proto '=https,file' --proto-redir '=https' --retry 3 -o "$2" "$1" ||
    die "could not download $1 (the releases there are: https://github.com/Runitupshawty/matchmark/releases)"
}

sha256() {
  if command -v sha256sum > /dev/null; then
    sha256sum "$1"
  else
    shasum -a 256 "$1"
  fi | cut -d ' ' -f 1
}

# In a function, so that a download of this script that breaks off does nothing.
main() {
  local releases=https://github.com/Runitupshawty/matchmark/releases
  local prefix=${MATCHMARK_PREFIX:-$HOME/.local}
  local asked=${MATCHMARK_VERSION:-}
  asked=${asked#v}

  local system platform
  system="$(uname -s) on $(uname -m)"
  case $system in
    'Linux on x86_64') platform=linux-x86_64 ;;
    'Linux on aarch64' | 'Linux on arm64') platform=linux-arm64 ;;
    'Darwin on arm64') platform=macos-arm64 ;;
    *) die "there is no release for $system; build Matchmark from its source, as the README says" ;;
  esac

  local from=$releases/latest/download
  [ -z "$asked" ] || from=$releases/download/v$asked
  from=${MATCHMARK_DOWNLOAD:-$from}

  # not `local`: the trap runs after this function has ended
  work=$(mktemp -d)
  trap 'rm -rf "$work"' EXIT

  local file=matchmark-$platform.tar.gz wanted
  fetch "$from/SHA256SUMS" "$work/SHA256SUMS"
  fetch "$from/$file" "$work/$file"
  wanted=$(awk -v file="$file" '$2 == file { print $1 }' "$work/SHA256SUMS")
  [ -n "$wanted" ] || die "there is no checksum for $file in $from/SHA256SUMS"
  [ "$(sha256 "$work/$file")" = "$wanted" ] ||
    die "the checksum of $file is wrong: the download is broken or was changed. Nothing was installed."

  tar -xzf "$work/$file" -C "$work"
  local program=$work/matchmark/matchmark toolchain said
  toolchain=$(cat "$work/matchmark/lean-toolchain")
  said=$("$program" --version) || die "the program does not run on this computer"
  [ -z "$asked" ] || [[ $said == "matchmark $asked "* ]] ||
    die "version $asked was asked for, but the download is: $said"

  local elan_home=${ELAN_HOME:-$HOME/.elan} elan
  if ! elan=$(command -v elan); then
    elan=$elan_home/bin/elan
    if [ ! -x "$elan" ]; then
      echo "Installing elan, the Lean version manager: https://github.com/leanprover/elan"
      fetch https://elan.lean-lang.org/elan-init.sh "$work/elan-init.sh"
      sh "$work/elan-init.sh" -y --default-toolchain none --no-modify-path ||
        die "elan could not be installed"
    fi
  fi
  local elan_bin
  elan_bin=$(cd "$(dirname "$elan")" && pwd)

  echo "Making sure that $toolchain is there (a large download the first time)"
  "$elan" run --install "$toolchain" lake --version > /dev/null ||
    die "elan could not install $toolchain"

  mkdir -p "$prefix/bin" "$prefix/lib/matchmark"
  prefix=$(cd "$prefix" && pwd)
  local lib=$prefix/lib/matchmark start=$prefix/bin/matchmark
  cp "$work/matchmark/LICENSE" "$lib/LICENSE"
  cp "$program" "$lib/matchmark.new"
  chmod 755 "$lib/matchmark.new"
  mv -f "$lib/matchmark.new" "$lib/matchmark"

  # The program calls `lake` and `lean`. A short script puts elan's first, whatever the PATH holds.
  # shellcheck disable=SC2016 # the dollar signs are for the script that is written
  {
    echo '#!/usr/bin/env bash'
    echo '# Written by tools/install.sh of Matchmark.'
    [ -z "${ELAN_HOME:-}" ] || printf 'export ELAN_HOME="${ELAN_HOME:-"%q"}"\n' "$ELAN_HOME"
    printf 'export PATH=%q:"$PATH"\n' "$elan_bin"
    printf 'exec %q "$@"\n' "$lib/matchmark"
  } > "$start.new"
  chmod 755 "$start.new"
  mv -f "$start.new" "$start"

  echo "Installed $said as $start"
  case :$PATH: in
    *:"$prefix/bin":*) ;;
    *) echo "$prefix/bin is not on your PATH yet: add it to use the command 'matchmark' by its name." ;;
  esac
}

main "$@" < /dev/null
