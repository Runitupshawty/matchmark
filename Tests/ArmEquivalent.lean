/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.ArmEquivalent
import Tests.Samples

/-! Checks the search for a proof that two pieces of Arm code do the same, and how it ends. -/

namespace Tests.ArmEquivalent

open Matchmark Matchmark.Prove Armv6M Samples

def ret : BitVec 16 := 0x4770

/-- The condition without which nothing has to return: the lowest bit of `lr` is one. -/
def odd : Armv6M.Cond := .bit 14 0 true

/-- A claim about code that ends with `bx lr`, for inputs with an odd `lr`. It compares the flags. -/
def flags (left right : List (BitVec 16)) (assume : List Armv6M.Cond := []) (mayDiffer : List Reg := []) :
    Armv6M.Claim :=
  ⟨left ++ [ret], right ++ [ret], odd :: assume, mayDiffer, true, false⟩

/-- The same claim about the registers alone. -/
def registers (c : Armv6M.Claim) : Armv6M.Claim := { c with compareFlags := false }

/--
A claim about code given whole, with its return and the words behind it, that starts at a multiple of four.
It compares the flags.
-/
def whole (left right : List (BitVec 16)) (assume : List Armv6M.Cond := []) (mayDiffer : List Reg := []) :
    Armv6M.Claim :=
  ⟨left, right, odd :: assume, mayDiffer, true, true⟩

/-- `ldr r0, [pc, #0]`, `bx lr` and the word 0x12345678 -/
def loaded : List (BitVec 16) := [0x4800, ret, 0x5678, 0x1234]

/-- `movs r0, #0x12`, then three times `lsls r0, r0, #8` and `adds` of the next byte: 0x12345678 built -/
def built : List (BitVec 16) := [0x2012, 0x0200, 0x3034, 0x0200, 0x3056, 0x0200, 0x3078, ret]

/-- `ands r0, r1` twice and once -/
def andsTwice : Armv6M.Claim := registers (flags [0x4008, 0x4008] [0x4008])

/-- `adds r0, r0, r1` and `adds r0, r1, r0` -/
def swapped : Armv6M.Claim := flags [0x1840] [0x1808]

/--
Claims that are false only because of the flag in the name: about the registers alone, they hold.
In all of them the conditions leave one input for the registers that are read.
-/
def oneFlag : List (String × Armv6M.Claim) := [
  -- `ands r0, r0` and `ands r1, r1`
  ("N", flags [0x4000] [0x4009] [.eq 0 0x80000000, .eq 1 1]),
  ("Z", flags [0x4000] [0x4009] [.eq 0 0, .eq 1 1]),
  -- `subs r2, r0, r0` borrows nothing, so C is one; and `movs r2, #0` leaves C alone
  ("C", flags [0x1a02] [0x2200] [.flag .c false, .flag .v false]),
  -- `adds r2, r0, r1` gets to the lowest negative number from a positive one, `adds r2, r3, r4` starts there
  ("V", flags [0x1842] [0x191a] [.eq 0 0x7fffffff, .eq 1 1, .eq 3 0x80000000, .eq 4 0])]

/--
`adds r2, r0, r1` and `movs r3, #0; subs r3, r3, r1; subs r2, r0, r3`. The flags are the same, unless `r1` is
0, which changes C, or 0x80000000, which changes V.
-/
def lessTheNegative (assume : List Armv6M.Cond) : Armv6M.Claim :=
  flags [0x1842] [0x2300, 0x1a5b, 0x1ac2] assume [3]

/-- Compare code when `r1` holds `amount`. -/
def shifted (left : List (BitVec 16)) (amount : Word) (right : List (BitVec 16))
    (assume : List Armv6M.Cond := []) : Armv6M.Claim :=
  flags left right (.eq 1 amount :: assume)

/-- `adds r0, r0, r2; adcs r1, r3`, which adds the 64-bit number in `r3:r2` to the one in `r1:r0` -/
def wide : List (BitVec 16) := [0x1880, 0x4159]

/-- `adds r0, r2, r0; adcs r3, r1; movs r1, r3`, the same sum with its inputs swapped -/
def wideSwapped : List (BitVec 16) := [0x1810, 0x414b, 0x0019]

/-- `movs r1, #3`, then `adds r0, r0, r2; subs r1, #1; bne` back to the sum -/
def threeRounds : List (BitVec 16) := [0x2103, 0x1880, 0x3901, 0xd1fc]

/-- `cmp r1, #0; beq` to the return, then `adds r0, r0, r2; subs r1, #1; bne` back to the sum -/
def countDown : List (BitVec 16) := [0x2900, 0xd002, 0x1880, 0x3901, 0xd1fc]

/-- `movs r3, #0; b` to the test, `adds r0, r0, r2; adds r3, #1`, and the test `cmp r3, r1; bcc` back to the sum -/
def countUp : List (BitVec 16) := [0x2300, 0xe001, 0x1880, 0x3301, 0x428b, 0xd3fb]

/-- `adds r0, r0, r2; movs r3, #0; adcs r1, r3` -/
def carryAdded : List (BitVec 16) := [0x1880, 0x2300, 0x4159]

/-- Code with branches, loops and other returns. -/
def provedWays : List (String × Armv6M.Claim) := [
  -- `cmp r0, r1; bge; mov r0, r1` and `cmp r1, r0; blt; mov r0, r1`
  ("the larger of two numbers", registers (flags [0x4288, 0xda00, 0x4608] [0x4281, 0xdb00, 0x4608])),
  -- `cmp r0, r1; bcs; mov r0, r1` and `cmp r1, r0; bls; mov r0, r1`
  ("the larger of two numbers without sign", registers (flags [0x4288, 0xd200, 0x4608] [0x4281, 0xd900, 0x4608])),
  -- `cmp r0, #0; bge; rsbs r0, r0, #0` and `asrs r1, r0, #31; adds r0, r0, r1; eors r0, r1`
  ("an absolute value without a branch",
    registers (flags [0x2800, 0xda00, 0x4240] [0x17c1, 0x1840, 0x4048] [] [1])),
  ("three rounds and none", registers (flags threeRounds [0x1880, 0x1880, 0x1880] [] [1])),
  ("a loop that counts down and one that counts up", registers (flags countDown countUp [.below 1 4] [1, 3])),
  -- the last `subs` leaves Z and C set, as `movs r1, #0; cmp r1, #0` does
  ("the flags after a loop", flags threeRounds [0x1880, 0x1880, 0x1880, 0x2100, 0x2900]),
  -- `adds r0, r0, r2; bcc; adds r1, #1`
  ("a branch on the carry of a sum", registers (flags [0x1880, 0xd300, 0x3101] carryAdded [] [3])),
  -- `cmp r0, #5; beq` to `movs r0, #1`, else `movs r0, #0; b` behind it, and the two ways exchanged
  ("two ways exchanged", flags [0x2805, 0xd001, 0x2000, 0xe000, 0x2001] [0x2805, 0xd101, 0x2001, 0xe000, 0x2000]),
  ("the same branch twice", ⟨[0x2800, 0xd000, 0x2001, ret], [0x2800, 0xd000, 0x2001, ret], [odd], [], true, false⟩),
  ("a jump on the right", flags [] [0xe000, 0x2001]),
  -- `b` over `muls`
  ("a jump over an instruction that is not covered", flags [] [0xe000, 0x4348]),
  -- `mov r3, lr; bx r3`
  ("a return through r3", ⟨[0x4673, 0x4718], [ret], [odd], [3], true, false⟩),
  -- `cmp r0, #0; beq` over a `bx lr`, and `nop`
  ("two returns", registers (flags [0x2800, 0xd000, ret] [])),
  -- `cmp r0, #0; beq` to `bx lr`, else `muls`, which the model does not cover
  ("a way that no input takes", registers (flags [0x2800, 0xd000, 0x4348] [] [.eq 0 0]))]

def proved : List (String × Armv6M.Claim) := [
  ("a 64-bit sum in two orders", flags wide wideSwapped [] [3]),
  ("a 64-bit sum in two orders, the registers alone", registers (flags wide wideSwapped [] [3])),
  -- `adcs r0, r1` and `adcs r1, r0; movs r0, r1`
  ("a sum with carry with its inputs swapped", flags [0x4148] [0x4141, 0x0008] [] [1]),
  ("adcs without a carry is adds", flags [0x4148] [0x1840] [.flag .c false]),
  ("sbcs with C set is subs", flags [0x4188] [0x1a40] [.flag .c true]),
  -- `mvns r2, r1; adcs r0, r2`
  ("sbcs adds the inverse", flags [0x4188] [0x43ca, 0x4150] [] [2]),
  -- `subs r2, r0, r0` sets C, and `adds r0, #1`
  ("adcs after a carry adds one more", registers (flags [0x1a02, 0x4148] [0x1a02, 0x1840, 0x3001])),
  ("register left shift by 4", flags [0x4088] [0x0100] [.eq 1 4]),
  ("signed register shift by 32", flags [0x4108] [0x1000] [.eq 1 32]),
  ("signed register shift by 255", flags [0x4108] [0x1000] [.eq 1 255]),
  ("left shift by 0", flags [0x4088] [0x0000] [.eq 1 0]),
  ("left shift by 256", flags [0x4088] [0x0000] [.eq 1 256]),
  ("signed shift by 0", flags [0x4108] [0x0000] [.eq 1 0]),
  ("signed shift by 256", flags [0x4108] [0x0000] [.eq 1 256]),
  ("rotation by 0", flags [0x41c8] [0x0000] [.eq 1 0]),
  ("rotation by 256", flags [0x41c8] [0x0000] [.eq 1 256]),
  ("left shift by 33", flags [0x4088] [0x2000] [.eq 1 33, .flag .c false]),
  ("rotation by 64 and 32", flags [0x41c8] [0x41d0] [.eq 1 64, .eq 2 32]),
  ("two rotations by 8", flags [0x41c8, 0x41c8] [0x41d0] [.eq 1 8, .eq 2 16]),
  ("rotation by 32 preserves registers", registers (flags [0x41c8] [] [.eq 1 32])),
  ("cmp and subtract", flags [0x4288] [0x1a42] [] [2]),
  ("cmn and add", flags [0x42c8] [0x1842] [] [2]),
  ("cmn commutes", flags [0x42c8] [0x42c1]),
  ("cmp constant", flags [0x4288] [0x2805] [.eq 1 5]),
  ("tst and ands", flags [0x4208] [0x4008] [] [0]),
  ("cmp high register", flags [0x4588] [0x4288] [.eq 0 7, .eq 8 7]),
  ("cmp zero and tst", flags [0x2800] [0x4200] [.flag .c true, .flag .v false]),
  ("cmp constant preserves registers", registers (flags [0x2805] [])),
  ("cmp preserves registers", registers (flags [0x4288] [])),
  ("cmn preserves registers", registers (flags [0x42c8] [])),
  ("tst preserves registers", registers (flags [0x4208] [])),
  ("constant lsrs 3", shifted [0x40c8] 3 [0x08c0]),
  ("constant lsrs 32", shifted [0x40c8] 32 [0x0800]),
  ("register move and add zero", flags [0x0008] [0x1c08] [.flag .c false, .flag .v false]),
  ("two constant left shifts", flags [0x0040, 0x0040] [0x0080]),
  ("two constant signed shifts", flags [0x1400, 0x1400] [0x1000]),
  ("add constant equals register", flags [0x1cc8] [0x1888] [.eq 2 3]),
  ("reverse subtract equals register", flags [0x4248] [0x1a50] [.eq 2 0]),
  ("subtract constant equals register", flags [0x1ec8] [0x1a88] [.eq 2 3]),
  ("subtract zero sets carry", flags [0x3800] [0x4000] [.flag .c true, .flag .v false]),
  ("add zero clears carry", flags [0x3000] [0x4000] [.flag .c false, .flag .v false]),
  ("two additions", registers (flags [0x3001, 0x3002] [0x3003])),
  ("255 is positive", flags [0x30ff] [0x1840] [.eq 1 255]),
  ("bit clear is inverse then and", flags [0x4388] [0x43ca, 0x4010] [] [2]),
  ("De Morgan", flags [0x4308, 0x43c0] [0x43c0, 0x43c9, 0x4008] [] [1]),
  ("eors preserves C and V", flags [0x4048] [0x2000] [.eq 0 0, .eq 1 0, .flag .c true, .flag .v true]),
  ("orrs preserves C and V", flags [0x4308] [0x2000] [.eq 0 0, .eq 1 0, .flag .c true, .flag .v true]),
  ("bics preserves C and V", flags [0x4388] [0x2000] [.eq 0 0, .eq 1 0, .flag .c true, .flag .v true]),
  ("mvns preserves C and V", flags [0x43c8] [0x2000] [.eq 0 0, .eq 1 0xffffffff, .flag .c true, .flag .v true]),
  ("`ands` twice and once", andsTwice),
  ("`ands` twice and once, with the flags", { andsTwice with compareFlags := true }),
  ("a sum with its inputs swapped", registers swapped),
  ("a sum with its inputs swapped, with the flags", swapped),
  ("adding 5 and subtracting -5", flags [0x1842] [0x1ac2] [.eq 1 5, .eq 3 (-5)]),
  ("adding a number and subtracting its negative", lessTheNegative [.bit 1 31 false, .bit 1 0 true]),
  -- `subs r2, r0, r0` and `movs r2, #0`: no borrow
  ("the carry says that nothing was borrowed", flags [0x1a02] [0x2200] [.flag .c true, .flag .v false]),
  -- `ands r0, r0` keeps C and V
  ("a shift by 0", shifted [0x40c8] 0 [0x4000]),
  ("a shift by 1", shifted [0x40c8] 1 [0x2001] [.eq 0 2, .flag .c false]),
  ("a shift by 31", shifted [0x40c8] 31 [0x2001] [.eq 0 0x80000000, .flag .c false]),
  -- `subs r2, r0, r1` borrows; `ands r2, r2` keeps the initial carry and overflow.
  ("the carry says that a borrow occurred", flags [0x1a42] [0x4012]
    [.eq 0 0, .eq 1 1, .eq 2 0xffffffff, .flag .c false, .flag .v false]),
  -- `movs r0, #0`
  ("a shift by 32, with a carry", shifted [0x40c8] 32 [0x2000] [.bit 0 31 true, .flag .c true]),
  ("a shift by 32, without a carry", shifted [0x40c8] 32 [0x2000] [.bit 0 31 false, .flag .c false]),
  ("a shift by 33", shifted [0x40c8] 33 [0x2000] [.flag .c false]),
  ("a shift by 255", shifted [0x40c8] 255 [0x2000] [.flag .c false]),
  ("a shift by 256", shifted [0x40c8] 256 [0x4000]),
  -- `lsrs r0, r2`
  ("a shift by 257", shifted [0x40c8] 257 [0x40d0] [.eq 2 1]),
  -- `movs r2, #255; ands r2, r1; lsrs r0, r2`
  ("the lowest eight bits of any amount", flags [0x40c8] [0x22ff, 0x400a, 0x40d0] [] [2]),
  -- `lsrs r0, r1` twice and `lsrs r0, r2`
  ("two shifts by 1 and one by 2", flags [0x40c8, 0x40c8] [0x40d0] [.eq 1 1, .eq 2 2]),
  ("a number below a limit", registers (shifted [0x40c8] 3 [0x2000] [.below 0 8])),
  -- `movs r3, #7`
  ("a register that may differ", registers (flags [0x2307] [] [] [3])),
  ("a return address that is given", { andsTwice with assume := [.eq 14 5] }),
  -- `movs r0, #1` behind the first return, and a halfword that is no instruction
  ("code behind a return", { swapped with left := swapped.left ++ [0x2001, ret, 0xffff] }),
  -- `movs r0, #255; ands r0, r1`
  ("uxtb keeps the lowest byte", registers (flags [0xb2c8] [0x20ff, 0x4008])),
  -- `lsls r0, r1, #16; lsrs r0, r0, #16`, and the same shifts by 24 and with `asrs`
  ("uxth is two shifts", registers (flags [0xb288] [0x0408, 0x0c00])),
  ("sxth is two shifts", registers (flags [0xb208] [0x0408, 0x1400])),
  ("sxtb is two shifts", registers (flags [0xb248] [0x0608, 0x1600])),
  ("a word reversed twice", registers (flags [0xba08, 0xba00] [0x0008])),
  ("halfwords reversed twice", registers (flags [0xba48, 0xba40] [0x0008])),
  -- `movs r2, #16; movs r0, r1; rors r0, r2`
  ("rev and rev16 swap the halfwords", registers (flags [0xba08, 0xba40] [0x2210, 0x0008, 0x41d0] [] [2])),
  ("revsh is rev16 and sxth", flags [0xbac8] [0xba48, 0xb200]),
  ("uxth of a byte changes nothing, the flags either", flags [0xb2c8, 0xb280] [0xb2c8]),
  -- `mov r8, lr; mov lr, r0; add r1, lr; mov lr, r8` and `add r1, r0`
  ("lr saved in a high register, used and put back", flags [0x46f0, 0x4686, 0x4471, 0x46c6] [0x4401] [] [8]),
  -- `mov lr, r0; add r1, r0` in both orders: `lr` may be even at the start, it is odd at the end
  ("a return address that the code sets",
    ⟨[0x4686, 0x4401, ret], [0x4401, 0x4686, ret], [.bit 0 0 true], [], false, false⟩),
  -- `add r8, r9` and the same sum through r12
  ("a sum of high registers", registers (flags [0x44c8] [0x46c4, 0x46c8, 0x44e0] [] [12])),
  ("mov r8, r8 is nop", flags [0x46c0] [0xbf00]),
  ("nop changes nothing", flags [0xbf00] []),
  -- `mov sp, r0` and `mov sp, r0; mov sp, sp`
  ("sp written twice", flags [0x4685] [0x4685, 0x46ed]),
  -- `add sp, r1` with r1 zero, if `sp` is a multiple of four
  ("sp aligned by the conditions", flags [0x448d] [] [.eq 1 0, .bit 13 0 false, .bit 13 1 false]),
  -- `mov r1, r0` and `movs r1, r0`, without the flags
  ("mov of low registers", registers (flags [0x4601] [0x0001])),
  ("a loaded word and the same number built", registers (whole loaded built)),
  -- the word 0x12344770 in both, after a `nop` the `bx lr` that is its lower half is also run
  ("a word that is also run as an instruction", whole [0xbf00, 0x4800, ret, 0x1234] [0x4800, ret, ret, 0x1234]),
  -- `ldr r1, [pc, #4]` and `ldr r1, [pc, #0]`
  ("the last word of the list", whole [0x4901, ret, 0, 0, 0x5678, 0x1234] [0x4900, ret, 0x5678, 0x1234]),
  -- `movs r0, #0xf0; lsls r1, r0, #8; orrs r0, r1; lsls r1, r0, #16; orrs r0, r1`
  ("0xf0f0f0f0 loaded and built",
    registers (whole [0x4800, ret, 0xf0f0, 0xf0f0] [0x20f0, 0x0201, 0x4308, 0x0401, 0x4308, ret] [] [1])),
  -- `movs r0, #0` sets N to zero and Z to one, the load keeps them
  ("a load of zero and movs, when the flags are as movs sets them",
    whole [0x4800, ret, 0, 0] [0x2000, ret] [.flag .n false, .flag .z true])] ++
  oneFlag.map fun (flag, c) => (s!"all but the flag {flag}", registers c)

/-- Claims about code with branches, loops and other returns that do not hold. -/
def refutedWays : List (String × Armv6M.Claim) := [
  -- `bcs` for `bge`
  ("the larger of two numbers, once without sign",
    registers (flags [0x4288, 0xda00, 0x4608] [0x4288, 0xd200, 0x4608])),
  ("the larger of two numbers, with the flags", flags [0x4288, 0xda00, 0x4608] [0x4281, 0xdb00, 0x4608]),
  -- `bgt` and `bge` differ only for 7
  ("one number at the limit", registers (flags [0x2807, 0xda00, 0x2000] [0x2807, 0xdc00, 0x2000])),
  ("three rounds and two", registers (flags threeRounds [0x1880, 0x1880] [] [1])),
  ("three rounds and four", registers (flags threeRounds [0x1880, 0x1880, 0x1880, 0x1880] [] [1])),
  -- the shortest runs agree, and only the longest one shows the difference
  ("a loop and at most two sums", registers (flags countDown
    [0x2900, 0xd005, 0x1880, 0x3901, 0xd002, 0x1880, 0x3901, 0xd1ff] [.below 1 5] [1])),
  ("the counter of a loop", registers (flags countDown countUp [.below 1 4] [3])),
  ("the carry after a loop", flags threeRounds [0x1880, 0x1880, 0x1880, 0x2100]),
  ("a branch on no carry of a sum", registers (flags [0x1880, 0xd200, 0x3101] carryAdded [] [3])),
  -- `adds r3, #0` between them clears the carry
  ("a carry that is lost on the way", registers (flags carryAdded [0x1880, 0x2300, 0x3300, 0x4159] [] [3])),
  -- the way without the branch sets the flags again
  ("a flag set again on one way", flags [0x2800, 0xd000, 0x2900] [0x2800]),
  -- `mov r3, lr; bx r3`, and r3 counts
  ("a return through r3, which counts", ⟨[0x4673, 0x4718], [ret], [odd], [], true, false⟩),
  -- `cmp r0, #0; beq` over `bx r1`
  ("a second return through another register",
    ⟨[0x2800, 0xd000, 0x4708, ret], [ret], [odd, .bit 1 0 true], [], false, false⟩)]

/-- Claims that do not hold. The solver has to name an input that shows it. -/
def refuted : List (String × Armv6M.Claim) := [
  -- about the registers alone, the C flag that comes in still counts
  ("adcs is not adds", registers (flags [0x4148] [0x1840])),
  ("sbcs is not subs", registers (flags [0x4188] [0x1a40])),
  -- `adds r0, r0, r2; adds r1, r1, r3`
  ("a 64-bit sum that drops the carry", registers (flags wide [0x1880, 0x18c9])),
  ("adcs changes flags", flags [0x4148] [0x1840, 0x3001] [.flag .c true]),
  ("sbcs changes flags", flags [0x4188] [0x1a40, 0x3801] [.flag .c false]),
  ("signed and unsigned right shift", flags [0x4108] [0x40c8] [.eq 1 1, .bit 0 31 true]),
  ("left shift by 32 sets carry", flags [0x4088] [0x2000] [.eq 1 32, .bit 0 0 true, .flag .c false]),
  ("left shift by 32 clears carry", flags [0x4088] [0x2000] [.eq 1 32, .bit 0 0 false, .flag .c true]),
  ("signed and unsigned shift by 33", flags [0x4108] [0x40c8] [.eq 1 33, .bit 0 31 true]),
  ("rotation by 32 changes carry", flags [0x41c8] [0x0000] [.eq 1 32, .bit 0 31 true, .flag .c false]),
  ("left shift by zero changes flags", flags [0x4088] [] [.eq 1 0]),
  ("signed shift by zero changes flags", flags [0x4108] [] [.eq 1 0]),
  ("rotation by zero changes flags", flags [0x41c8] [] [.eq 1 0]),
  ("cmp reversed", flags [0x4281] [0x4288]),
  ("cmn differs from cmp", flags [0x42c8] [0x4288]),
  ("cmp different constants", flags [0x2805] [0x2806]),
  ("cmp zero changes carry", flags [0x2800] [0x4200] [.flag .v false]),
  ("cmp zero changes overflow", flags [0x2800] [0x4200] [.flag .c true]),
  ("cmp high differs", flags [0x4588] [0x4288]),
  ("cmp constant changes flags", flags [0x2805] []),
  ("cmp changes flags", flags [0x4288] []),
  ("cmn changes flags", flags [0x42c8] []),
  ("tst changes flags", flags [0x4208] []),
  ("different left shift amounts", registers (flags [0x0040] [0x0080])),
  ("different right shift amounts", registers (flags [0x0840] [0x0880])),
  ("different signed shift amounts", registers (flags [0x1040] [0x1080])),
  ("signed shift carry at 32", flags [0x1000] [0x17c0]),
  ("register move preserves carry", flags [0x0008] [0x1c08] [.flag .v false]),
  ("right shift 32 changes carry", flags [0x0800] [0x2000]),
  ("255 is not minus one", registers (flags [0x30ff] [0x1840] [.eq 1 0xffffffff])),
  ("add different constants", flags [0x3001] [0x3002]),
  ("subtract different constants", flags [0x3801] [0x3802]),
  ("subtract zero changes only carry", flags [0x3800] [0x4000] [.flag .c false, .flag .v false]),
  ("negation changes only overflow", flags [0x4248] [0x4000]
    [.eq 0 0x80000000, .eq 1 0x80000000, .flag .c false, .flag .v false]),
  ("negation is not identity", flags [0x4240] [0x4000]),
  ("or differs from xor with a shared bit", flags [0x4308] [0x4048] [.bit 0 0 true, .bit 1 0 true]),
  ("subtraction is not commutative", registers (flags [0x1a40] [0x1a08])),
  -- `movs r0, #0` and `movs r0, #1`
  ("another number", registers (flags [0x2000] [0x2001])),
  ("another number, without a condition on `lr`", ⟨[0x2000, ret], [0x2001, ret], [], [], false, false⟩),
  ("a number that reaches the limit", registers (shifted [0x40c8] 3 [0x2000] [.below 0 9])),
  ("the carry of 0", lessTheNegative [.bit 1 31 false]),
  ("the overflow of a single number", lessTheNegative [.bit 1 31 true]),
  -- `subs r0, r0, r0` sets C
  ("a shift by 0 does not set the carry", shifted [0x40c8] 0 [0x1a00] [.eq 0 0, .flag .v false]),
  ("the carry of a shift by 32", shifted [0x40c8] 32 [0x2000] [.flag .c false]),
  ("no carry after a shift by 33", shifted [0x40c8] 33 [0x2000] [.bit 0 31 true, .flag .c true]),
  -- `movs r2, #31; ands r2, r1; lsrs r0, r2`
  ("five bits of the amount are not enough", registers (flags [0x40c8] [0x221f, 0x400a, 0x40d0] [] [2])),
  -- `movs r2, #127` in the same place
  ("seven bits of the amount are not enough", registers (flags [0x40c8] [0x227f, 0x400a, 0x40d0] [] [2])),
  -- each byte instruction against one that differs from it in the sign, in the width or in the order
  ("sxtb is not uxtb", registers (flags [0xb248] [0xb2c8])),
  ("sxth is not uxth", registers (flags [0xb208] [0xb288])),
  ("uxtb is not uxth", registers (flags [0xb2c8] [0xb288])),
  ("uxth is not a move", registers (flags [0xb288] [0x0008])),
  ("rev is not rev16", registers (flags [0xba08] [0xba48])),
  -- `movs r2, #16; movs r0, r1; rors r0, r2`
  ("rev16 does not swap the halfwords", registers (flags [0xba48] [0x2210, 0x0008, 0x41d0] [] [2])),
  ("revsh is not sxth", registers (flags [0xbac8] [0xb208])),
  ("uxtb keeps the flags and ands does not", flags [0xb2c8] [0x20ff, 0x4008]),
  -- one claim for each instruction with high registers that changes something
  ("mov r8, r1 changes r8", flags [0x4688] []),
  ("mov lr, r0 returns elsewhere", flags [0x4686] []),
  ("mov lr, r0 returns elsewhere, also with lr under mayDiffer", flags [0x4686] [] [] [14]),
  ("add lr, r1 returns elsewhere", flags [0x448e] [] [.eq 1 2]),
  ("mov sp, r0 changes sp", flags [0x4685] []),
  ("add r8, r9 changes r8", flags [0x44c8] []),
  ("add r8, r9 is not add r9, r8", registers (flags [0x44c8] [0x44c1])),
  ("add r0, r1 is not mov r0, r1", registers (flags [0x4408] [0x4608])),
  ("mov is not movs, with the flags", flags [0x4601] [0x0001]),
  ("lr saved but not put back", flags [0x46f0, 0x4686, 0x4471] [0x4401] [] [8]),
  ("loads of different words", whole loaded [0x4800, ret, 0x5679, 0x1234]),
  ("a word that differs in its upper half", whole loaded [0x4800, ret, 0x5678, 0x1235]),
  ("the halves of a word exchanged", whole loaded [0x4800, ret, 0x1234, 0x5678]),
  -- after a `nop` the load reads 0x56784770
  ("the same code two bytes later", whole loaded [0xbf00, 0x4800, ret, 0x5678, 0x1234]),
  -- `ldr r1, [pc, #0]`
  ("a load into another register", whole loaded [0x4900, ret, 0x5678, 0x1234]),
  ("a load keeps the flags and movs does not", whole [0x4800, ret, 0, 0] [0x2000, ret]),
  ("a loaded word and the same number built, with the flags", whole loaded built)] ++
  oneFlag.map fun (flag, c) => (s!"only the flag {flag}", c)

def suite : Suite where
  name := "search for equivalence proofs of Arm code"
  run _ := do
    let search (c : Armv6M.Claim) : IO ArmEquivalent.Outcome := IO.FS.withTempDir fun dir => do
      -- if nothing meets the conditions, the search gets an input that does not count
      let start := (ArmDifferent.startOf c).getD (.replicate 19 1)
      ArmEquivalent.prove (← Workshop.setUpArm dir c) c start 120
    let describe : ArmEquivalent.Outcome → String
      | .proved _ => "proved"
      | .refuted input => s!"refuted: {repr (ArmDifferent.input input)}"
      | .failed reason => s!"failed: {reason}"
    let group (cases : List (String × Armv6M.Claim)) (good : Armv6M.Claim → ArmEquivalent.Outcome → Bool) :
        List (IO Result) :=
      cases.map fun (label, c) => do
        let outcome ← search c
        return check s!"{label}: {describe outcome}" (good c outcome)
    sideBySide <|
      group (proved ++ provedWays) (fun _ outcome => outcome matches .proved _) ++
      group (refuted ++ refutedWays) (fun c outcome => match outcome with
        -- the model itself says that the smaller input shows a difference
        | .refuted input => (ArmDifferent.simplify c input).any fun input =>
          armShows c (ArmDifferent.state input) (ArmDifferent.stepLimit c)
        | _ => false) ++
      group [("no condition on `lr`", { andsTwice with assume := [] })] (fun _ outcome => match outcome with
        | .failed reason => reason.contains "only if the lowest bit of `lr` is one"
        | _ => false) ++
      -- `add sp, r1` with r1 zero differs only where `sp` is not a multiple of four
      group [("no condition on `sp`", flags [0x448d] [] [.eq 1 0])] (fun _ outcome => match outcome with
        | .failed reason => reason.contains "{\"register\": \"sp\", \"bit\": 0, \"equals\": 0}" &&
          reason.contains "{\"register\": \"sp\", \"bit\": 1, \"equals\": 0}"
        | _ => false) ++
      -- nothing returns for these inputs, or there are none, and so nothing may be proved
      group [("an even `lr`", { andsTwice with assume := [.eq 14 4] }),
          ("conditions that nothing meets", { andsTwice with assume := [odd, .eq 0 1, .bit 0 0 false] }),
          ("a flag that is both", { andsTwice with assume := [odd, .flag .z true, .flag .z false] }),
          ("no return", { andsTwice with right := [0x4008] }),
          ("an unknown instruction", { andsTwice with right := [0x4008, 0xffff, ret] }),
          ("a word partly behind the list", whole loaded [0x4800, ret, 0x5678]),
          ("a word wholly behind the list", whole loaded [0x4801, ret, 0x5678, 0x1234])]
        (fun _ outcome => outcome matches .failed _) ++
      -- no proof can follow the code to its end, and the answer says where that is
      ([("a way that is not covered", registers (flags [0x2800, 0xd000, ret, 0x4348] []),
          ["the left code gets to instruction 4, 4348, which the model does not cover"]),
        ("a branch to no instruction", registers (flags [] [0x2800, 0xd010]),
          ["the right code gets to instruction 2, d010, `beq .+36`, and cannot go on there"]),
        ("a load in a claim without align", { whole loaded loaded with align := false },
          ["the left code gets to instruction 1, 4800, `ldr r0, [pc, #0]`, and cannot go on there"]),
        ("code without an end", ⟨[0xe7fe], [ret], [odd], [], false, false⟩,
          ["the left code does not return within", "a proof has to follow every step"]),
        ("a loop with 4294967296 rounds", registers (flags countUp countDown [.eq 1 0xffffffff] [1, 3]),
          ["the left code does not return within"]),
        ("a return through a register that is even", ⟨[0x4708], [0x4708], [odd], [], false, false⟩,
          ["Code returns with `bx r1` only if the lowest bit of `r1` is one, and no condition says so"])] :
        List (String × Armv6M.Claim × List String)).map (fun (label, c, texts) => do
          let outcome ← search c
          return check s!"{label}: {describe outcome}" <| match outcome with
            | .failed reason => texts.all fun text => reason.contains text
            | _ => false) ++
      -- both sides get the same rows, so that one clause is empty and nothing is left for the solver
      [("`adds` swapped", swapped), ("the same shift", flags [0x40c8] [0x40c8])].map fun (label, c) =>
        return check s!"{label}: the solver has something to do" <|
          (do
            let images ← ArmEquivalent.imageClaim c
            let input := ArmEquivalent.imageInput ((ArmDifferent.startOf c).getD (.replicate 19 1))
            let plans ← (Sat.plans images [input]).toOption
            Sat.Arm.problem c plans.left plans.right : Option Sat.Problem).any (·.cnf.clauses.any (·.isEmpty))

end Tests.ArmEquivalent
