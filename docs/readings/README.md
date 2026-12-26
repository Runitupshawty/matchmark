# Readings

Some files decide what a verdict means and whether it is given
([the list](../trusted-base.md#the-files-and-lines)). A change to them has to be read by somebody who did
not write it, a person or an agent. Each file in this folder says who read what, what they checked and
how they tried to get a wrong verdict.

Next to each file stands the name that Git gives to its content. `git show` with that name shows the
version that was read, if it is one that came to `main`. A deleted file is listed with `deleted-`
followed by the name of the version that was removed. Symbolic links in these files are refused.

`tools/check.sh readings` compares a branch with `main` and fails if it changes one of these files, the
Lean version, the audit or this check itself to a version that is not here. So GitHub does not merge a
change that nobody has read. It does merge two changes that were read one by one, even if they are about
different lines of the same file. And it takes a reader's word that somebody else wrote the change.

[AGENTS.md](../../AGENTS.md#reading-trusted-code) says how a reading goes.
