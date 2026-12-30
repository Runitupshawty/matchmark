/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.CallEquivalent
import Tests.CallDifferent
import Tests.CallLoopPairs
import Tests.CallMemoryPairs

/-!
Checks the search for proofs that two pieces of code with calls do the same: which pairs get one, and that a pair that
only looks alike gets none.
-/

namespace Tests.CallEquivalent

open Matchmark Matchmark.Prove Tests.Calls Tests.CallDifferent Tests.CallLoopPairs Tests.CallMemoryPairs

/-- `return g(2 * x) + 1;` on the left and `return g(2 * x) + 2;` on the right -/
def twiceAndMore : Calls.Claim := { twice with
  right := [⟨0x2000#32, [0xfe010113#32, 0x00112e23#32, 0x00a50533#32, 0x7f5010ef#32, 0x00250513#32, 0x01c12083#32,
    0x02010113#32, 0x00008067#32].map .word⟩] }

/-- `return g(2 * x) + 1;` where the right side returns to the address that is in the wrong place of its frame -/
def wrongSlot : Calls.Claim := { twice with
  right := [⟨0x2000#32, [0xfe010113#32, 0x00112e23#32, 0x00a50533#32, 0x7f5010ef#32, 0x00150513#32, 0x01812083#32,
    0x02010113#32, 0x00008067#32].map .word⟩] }

/-- The same number with a stack pointer that is 16 too low at the end -/
def lostFrame : Calls.Claim := { twice with
  right := [⟨0x2000#32, [0xfe010113#32, 0x00112e23#32, 0x00a50533#32, 0x7f5010ef#32, 0x00150513#32, 0x01c12083#32,
    0x01010113#32, 0x00008067#32].map .word⟩] }

/-- `return h(g(x) ^ x) + x;` with `x` in `s0` on the left and in the stack frame on the right -/
def several : Calls.Claim := claim { f with args := [10#5], results := [10#5] }
  [0xff010113#32, 0x00112623#32, 0x00812423#32, 0x00050413#32, 0x7f1010ef#32, 0x00854533#32, 0x0e8020ef#32,
     0x00850533#32, 0x00812403#32, 0x00c12083#32, 0x01010113#32, 0x00008067#32]
  [0xfe010113#32, 0x00112e23#32, 0x00a12223#32, 0x7f5010ef#32, 0x00412783#32, 0x00a7c533#32, 0x0e8020ef#32,
     0x00412783#32, 0x00a78533#32, 0x01c12083#32, 0x02010113#32, 0x00008067#32]
  [gNumber, { h with args := [10#5], results := [10#5] }]

/-- The same, but the right side adds the argument of `h` instead of `x`. -/
def severalMixed : Calls.Claim := claim { f with args := [10#5], results := [10#5] }
  [0xff010113#32, 0x00112623#32, 0x00812423#32, 0x00050413#32, 0x7f1010ef#32, 0x00854533#32, 0x0e8020ef#32,
     0x00850533#32, 0x00812403#32, 0x00c12083#32, 0x01010113#32, 0x00008067#32]
  [0xfe010113#32, 0x00112e23#32, 0x00a12223#32, 0x7f5010ef#32, 0x00412783#32, 0x00a7c533#32, 0x00a12223#32,
     0x0e4020ef#32, 0x00412783#32, 0x00a78533#32, 0x01c12083#32, 0x02010113#32, 0x00008067#32]
  [gNumber, { h with args := [10#5], results := [10#5] }]

/-- `return g(7);`, with the number in one step and in two, where `g` has a condition -/
def seven (cond : Cond) : Calls.Claim := claim { f with args := [10#5], results := [10#5] }
  [0xff010113#32, 0x00112623#32, 0x00700513#32, 0x7f5010ef#32, 0x00c12083#32, 0x01010113#32, 0x00008067#32]
  [0xff010113#32, 0x00112623#32, 0x00300513#32, 0x00450513#32, 0x7f1010ef#32, 0x00c12083#32, 0x01010113#32,
     0x00008067#32]
  [{ gNumber with assume := [cond] }]

/-- `return g(x * y * z);` and `return g(x * (y * z));` -/
def threeFactors : Calls.Claim := claim { f with args := [10#5, 11#5, 12#5], results := [10#5] }
  [0xff010113#32, 0x00112623#32, 0x02b50533#32, 0x02c50533#32, 0x7f1010ef#32, 0x00c12083#32, 0x01010113#32, 0x00008067#32]
  [0xff010113#32, 0x00112623#32, 0x02c585b3#32, 0x02b50533#32, 0x7f1010ef#32, 0x00c12083#32, 0x01010113#32, 0x00008067#32]
  [gNumber]

/-- `return g(x * y);` where the right side multiplies with this instruction in place of `mul a0, a0, a1` -/
def timesOther (product : RV32.Word) (left : RV32.Word := 0x02b50533#32) : Calls.Claim :=
  claim { f with args := [10#5, 11#5], results := [10#5] }
    [0xff010113#32, 0x00112623#32, left, 0x7f5010ef#32, 0x00c12083#32, 0x01010113#32, 0x00008067#32]
    [0xff010113#32, 0x00112623#32, product, 0x7f5010ef#32, 0x00c12083#32, 0x01010113#32, 0x00008067#32] [gNumber]

/-- `return g(x & 15);` with an `and` and with two shifts, where `g` has a condition -/
def lowBits (cond : Cond) : Calls.Claim := claim { f with args := [10#5], results := [10#5] }
  [0xff010113#32, 0x00112623#32, 0x00f57513#32, 0x7f5010ef#32, 0x00c12083#32, 0x01010113#32, 0x00008067#32]
  [0xff010113#32, 0x00112623#32, 0x01c51513#32, 0x01c55513#32, 0x7f1010ef#32, 0x00c12083#32, 0x01010113#32,
     0x00008067#32]
  [{ gNumber with assume := [cond] }]

/-- `return g((signed char)x);` with two shifts and with calculations, where `g` has a condition -/
def lowByte (cond : Cond) : Calls.Claim := claim { f with args := [10#5], results := [10#5] }
  [0xff010113#32, 0x00112623#32, 0x01851513#32, 0x41855513#32, 0x7f1010ef#32, 0x00c12083#32, 0x01010113#32,
     0x00008067#32]
  [0xff010113#32, 0x00112623#32, 0x0ff57513#32, 0x08054513#32, 0xf8050513#32, 0x7ed010ef#32, 0x00c12083#32,
     0x01010113#32, 0x00008067#32]
  [{ gNumber with assume := [cond] }]

/-- `return g(8 * x);` with a shift and with an addition, where `g` has a condition -/
def timesEight (cond : Cond) : Calls.Claim := claim { f with args := [10#5], results := [10#5] }
  [0xff010113#32, 0x00112623#32, 0x00351513#32, 0x7f5010ef#32, 0x00c12083#32, 0x01010113#32, 0x00008067#32]
  [0xff010113#32, 0x00112623#32, 0x00a50533#32, 0x00251513#32, 0x7f1010ef#32, 0x00c12083#32, 0x01010113#32,
     0x00008067#32]
  [{ gNumber with assume := [cond] }]

/-- `return g(x & 15);` and `return g(x);`, where `f` has a condition -/
def needlessMask (cond : Cond) : Calls.Claim := claim { f with args := [10#5], results := [10#5], assume := [cond] }
  [0xff010113#32, 0x00112623#32, 0x00f57513#32, 0x7f5010ef#32, 0x00c12083#32, 0x01010113#32, 0x00008067#32]
  [0xff010113#32, 0x00112623#32, 0x7f9010ef#32, 0x00c12083#32, 0x01010113#32, 0x00008067#32]
  [gNumber]

/-- `return g((signed char)x);` and `return g(x);`, where `f` has a condition -/
def needlessSign (cond : Cond) : Calls.Claim := claim { f with args := [10#5], results := [10#5], assume := [cond] }
  [0xff010113#32, 0x00112623#32, 0x01851513#32, 0x41855513#32, 0x7f1010ef#32, 0x00c12083#32, 0x01010113#32,
     0x00008067#32]
  [0xff010113#32, 0x00112623#32, 0x7f9010ef#32, 0x00c12083#32, 0x01010113#32, 0x00008067#32]
  [gNumber]

/-- `g(2 * x); return 1;` and `g(2 * x); return 2;`, where `g` returns or not -/
def stops (returns : Bool) : Calls.Claim := claim { f with args := [10#5], results := [10#5] }
  [0xff010113#32, 0x00112623#32, 0x00151513#32, 0x7f5010ef#32, 0x00100513#32, 0x00c12083#32, 0x01010113#32,
     0x00008067#32]
  [0xff010113#32, 0x00112623#32, 0x00a50533#32, 0x7f5010ef#32, 0x00200513#32, 0x00c12083#32, 0x01010113#32,
     0x00008067#32]
  [{ gNumber with returns }]

/--
Ten calls, `x = g(x) ^ x; x = h(x) ^ x;` five times, with `x` in `s0` on the left and in the stack frame on the right
-/
def tenCalls : Calls.Claim := claim { f with args := [10#5], results := [10#5] }
  [0xff010113#32, 0x00112623#32, 0x00812423#32, 0x00912223#32, 0x00050413#32, 0x00040513#32, 0x7e9010ef#32,
     0x00a44433#32, 0x00040513#32, 0x0dc020ef#32, 0x00a44433#32, 0x00040513#32, 0x7d1010ef#32, 0x00a44433#32,
     0x00040513#32, 0x0c4020ef#32, 0x00a44433#32, 0x00040513#32, 0x7b9010ef#32, 0x00a44433#32, 0x00040513#32,
     0x0ac020ef#32, 0x00a44433#32, 0x00040513#32, 0x7a1010ef#32, 0x00a44433#32, 0x00040513#32, 0x094020ef#32,
     0x00a44433#32, 0x00040513#32, 0x789010ef#32, 0x00a44433#32, 0x00040513#32, 0x07c020ef#32, 0x00a44433#32,
     0x00040513#32, 0x00812403#32, 0x00412483#32, 0x00c12083#32, 0x01010113#32, 0x00008067#32]
  [0xfe010113#32, 0x00112e23#32, 0x00a12223#32, 0x7f5010ef#32, 0x00412783#32, 0x00f54533#32, 0x00a12223#32,
     0x0e4020ef#32, 0x00412783#32, 0x00f54533#32, 0x00a12223#32, 0x7d5010ef#32, 0x00412783#32, 0x00f54533#32,
     0x00a12223#32, 0x0c4020ef#32, 0x00412783#32, 0x00f54533#32, 0x00a12223#32, 0x7b5010ef#32, 0x00412783#32,
     0x00f54533#32, 0x00a12223#32, 0x0a4020ef#32, 0x00412783#32, 0x00f54533#32, 0x00a12223#32, 0x795010ef#32,
     0x00412783#32, 0x00f54533#32, 0x00a12223#32, 0x084020ef#32, 0x00412783#32, 0x00f54533#32, 0x00a12223#32,
     0x775010ef#32, 0x00412783#32, 0x00f54533#32, 0x00a12223#32, 0x064020ef#32, 0x00412783#32, 0x00f54533#32,
     0x01c12083#32, 0x02010113#32, 0x00008067#32]
  [gNumber, { h with args := [10#5], results := [10#5] }]

/-- `t0 = 1; g(); return t0;` on both sides: `g` may change `t0`, and leave another number there on each side. -/
def keptInScratch : Calls.Claim :=
  { changedByCall with right := changedByCall.left.map fun p => { p with start := 0x2000#32 } }

/-- `return g(2 * x) + 1;` where `g` needs more of the stack than `f` has left -/
def deepCall : Calls.Claim := { twice with calls := [{ gNumber with stack := 64 }] }

/-- `return g(2 * x) + 1;` where `f` has so many bytes of stack. With `g` the left side takes 48, the right side 64. -/
def withStack (bytes : Nat) : Calls.Claim := { twice with function := { twice.function with stack := bytes } }

/-- `return g(1);` with the code of `g` in the claim: `return x + 1;` with one instruction and with two -/
def withSameCode : Calls.Claim :=
  { withCode with right := withCode.right.take 1 ++
    [⟨0x4000#32, [.word 0x00100793#32, .word 0x00f50533#32, .word 0x00008067#32]⟩] }

/-- What the search has to find -/
inductive Expected
  | proof
  /-- the solver's values show a difference -/
  | difference
  /-- no proof, and a reason with these words -/
  | reason (part : String)

/-- `p` and `q` do not point to one number. -/
def notOne : List Cond := [.apart ⟨10#5, 0#32, 4, .write⟩ ⟨11#5, 0#32, 4, .write⟩]

/-- The eight bytes from `p` and from `q` do not share one. -/
def apartEight : List Cond := [.apart ⟨10#5, 0#32, 8, .read⟩ ⟨11#5, 0#32, 8, .read⟩]

/-- Pairs and what the search finds for them -/
def table : List (String × Calls.Claim × Expected) := [
  ("return g(2 * x) + 1 with a shift and with an addition", twice, .proof),
  ("return g(2 * x) + 1 and return g(2 * x) + 2", twiceAndMore, .difference),
  ("the return address from another place in the frame", wrongSlot, .difference),
  ("a stack pointer that is not back at the end", lostFrame, .difference),
  ("a number in a protected register and in the stack frame", keptAcrossCall, .proof),
  ("a number in the stack frame and below the stack pointer", belowTheStack,
    .reason "At the end the proof does not show that a0"),
  ("a register that the called function may change", changedByCall,
    .reason "At the end the proof does not show that a0"),
  ("the same number on both sides in such a register", keptInScratch,
    .reason "At the end the proof does not show that a0"),
  ("a called function that needs more stack than there is", deepCall, .reason "with 64 bytes for the function"),
  ("two calls with a number that is needed after both", several, .proof),
  ("the same with another number after the second call", severalMixed, .difference),
  ("ten calls", tenCalls, .proof),
  ("g(); h(); and h(); g();", otherOrder, .difference),
  ("g(); and nothing", leftOut, .difference),
  ("the code of g with one instruction and with two", withSameCode, .proof),
  ("g adds 1 and g adds 2", withCode, .difference),
  ("a0 = 7 for g(7)", seven (.eq 10#5 7#32), .proof),
  ("a0 = 8 for g(7)", seven (.eq 10#5 8#32), .reason "the condition a0 = 0x00000008 of g on the left side"),
  ("g(x * y) and g(y * x)", timesOther 0x02a58533#32, .proof),
  ("g(x * y) and g(x + y)", timesOther 0x00b50533#32, .difference),
  ("g(x / y) and g(y / x)", timesOther 0x02a5c533#32 (left := 0x02b54533#32), .reason "The code multiplies or divides"),
  ("g(x * y) and g(y * x), where g is only for numbers below 16", { timesOther 0x02a58533#32 with
    calls := [{ gNumber with assume := [.below 10#5 16#32] }] }, .reason "of g on the left side"),
  ("g(x * y * z) and g(x * (y * z))", threeFactors, .reason "The code multiplies or divides"),
  ("a0 below 16 for g(x & 15)", lowBits (.below 10#5 16#32), .proof),
  ("a0 below 15 for g(x & 15)", lowBits (.below 10#5 15#32), .reason "a0 below 0x0000000f (unsigned) of g"),
  ("a0 a multiple of 8 for g(8 * x)", timesEight (.multipleOf 10#5 8), .proof),
  ("a0 a multiple of 16 for g(8 * x)", timesEight (.multipleOf 10#5 16), .reason "a0 a multiple of 16 of g"),
  ("a0 a multiple of 3 for g(8 * x)", timesEight (.multipleOf 10#5 3),
    .reason "the proof does not cover the condition a0 a multiple of 3 of g"),
  ("a signed byte for g((signed char)x)", lowByte (.signed 10#5 8), .proof),
  ("a signed byte for g(8 * x)", timesEight (.signed 10#5 8), .reason "of g on the left side"),
  ("g(x & 15) and g(x) for x below 16", needlessMask (.below 10#5 16#32), .proof),
  ("g(x & 15) and g(x) for x below 17", needlessMask (.below 10#5 17#32), .difference),
  ("g((signed char)x) and g(x) for a signed byte", needlessSign (.signed 10#5 8), .proof),
  ("g((signed char)x) and g(x) for a signed number of 16 bits", needlessSign (.signed 10#5 16), .difference),
  ("other code after a call that does not return", stops false, .proof),
  ("other code after a call that returns", stops true, .difference),
  ("g(1) and g(2) where g is only for 7", assumeBroken,
    .reason "At call 1, of g, the proof does not show the condition"),
  ("a stack pointer that is no multiple of 16 at the call", unaligned,
    .reason "sp` on the left side is not known"),
  ("63 bytes of stack where the right side and g take 64", withStack 63,
    .reason "`sp` on the right side is not known to be a multiple of 16 with 32 bytes"),
  ("47 bytes of stack where the left side and g take 48", withStack 47,
    .reason "`sp` on the left side is not known to be a multiple of 16 with 32 bytes"),
  ("int x = 5; g(&x); and int x = 7; g(&x);", otherVariable, .difference),
  ("g(…, 5); and g(…, 7); on the stack", otherArgument, .difference),
  ("a load before and after g(&x)", movedLoad, .difference),
  ("other numbers in a register that is no result", otherScratchRegister, .reason "At the end the proof does not show"),
  ("a number that the called function perhaps reads", perhapsRead,
    .reason "At call 1, of g, the proof does not show that a1"),
  ("one answer of g with a branch", constantOfTwo, .difference),
  ("another number in the memory for an argument of the compared function", scratchByte, .proof),
  ("an address in the stack that is returned", addressReturned, .reason "At the end the proof does not show that a0"),
  ("g(&x)", localVariable, .proof),
  ("g(&x) without optimization on the right", localUnoptimized, .proof),
  ("g(&x) with another number in x", localOther, .difference),
  ("a load of x after g(&x) and before it", localMoved, .difference),
  ("x after g(&x), which only reads it", localKnown .read, .proof),
  ("x after g(&x), which writes to it", localKnown .write, .difference),
  ("x after g(&x), which leaves something in it", localKnown .scratch, .difference),
  ("a number in x and none for g(&x), which fills it", localUnset .fill, .proof),
  ("a number in x and none for g(&x), which reads it", localUnset .write, .reason "the 4 bytes from a0"),
  ("g(&x, &x) and g(&x, &y)", localTwice, .reason "share a byte"),
  ("a ninth argument", ninthArgument, .proof),
  ("another ninth argument", ninthOther, .difference),
  ("the ninth argument of the compared function", ownNinth, .proof),
  ("another calculation with it", ownNinthOther, .difference),
  ("what is left in the place of a ninth argument", scratchLater, .reason "At the end the proof does not show that a0"),
  ("memory of the caller", callerMemory .write .write, .proof),
  ("memory of the caller that the called function reads", callerMemory .write .read, .proof),
  ("memory of the caller that the compared function may not write to", callerMemory .read .read,
    .reason "not in memory that f gets for this"),
  ("memory of the caller, without optimization on the right", callerUnoptimized, .proof),
  ("a load of it after the call and before it", callerLoadMoved, .difference),
  ("another number in it at the end", callerOther, .difference),
  ("a load of it after a call that does not get it, and before", callerUnseen [],
    .reason "both sides have the same in the 4 bytes from a0"),
  ("a load of it after a call that only reads it at this place, and before", callerUnseen [⟨10#5, 0#32, 4, .read⟩],
    .difference),
  ("a load of it after a call that writes to it, and before", callerUnseen [⟨10#5, 0#32, 4, .write⟩], .difference),
  ("a load of it after a call that writes to it", callerLater [⟨10#5, 0#32, 4, .write⟩], .proof),
  ("a load of it after a call that does not get it", callerLater [],
    .reason "both sides have the same in the 4 bytes from a0"),
  ("*p = 1; *q = 2; and *p, where p is perhaps q", perhapsOnePlace [], .reason "4 bytes from a0"),
  ("*p = 1; *q = 2; and *p, where p is not q", perhapsOnePlace notOne, .proof),
  ("two stores in the other order, where p is perhaps q", otherStoreOrder [], .reason "4 bytes from a0"),
  ("two stores in the other order, where p is not q", otherStoreOrder notOne, .proof),
  ("ten calls of g(&x)", tenLocal, .proof),
  ("a copy from the memory of the caller to a local array", copyIn copy, .proof),
  ("the same with another calculation after it", copyInOther, .difference),
  ("a copy from one local array to another", copyLocal copy, .proof),
  ("the same with another number in the first one", copyLocalOther, .difference),
  ("a copy of 12 bytes from one local array of 8 to another", copyLocal (copy 12),
    .reason "At call 1, of g, the proof does not show the condition no byte in both the 12 bytes"),
  ("a condition that only parts of 12 bytes break", copyLocal { copy with assume := (copy 12).assume },
    .reason "At call 1, of g, the proof does not show the condition no byte in both the 12 bytes"),
  ("a copy to the next place of the same array", copyOverlap copy,
    .reason "At call 1, of g, the proof does not show the condition no byte in both the 8 bytes"),
  ("the same without a condition", copyOverlap { copy with assume := [] }, .proof),
  ("a copy from *p to *q, where p is perhaps q", copyBetween [],
    .reason "At call 1, of g, the proof does not show the condition no byte in both the 8 bytes"),
  ("a copy from *p to *q, where they are apart", copyBetween apartEight, .proof),
  ("a call for x below 0", behindCondition, .proof),
  ("a call for x below 0 and one for x up to 0", otherCondition, .difference),
  ("a loop with ten calls", tenRounds, .proof),
  ("a loop with ten calls, with -O1 and with -Os", tenRoundsSmall, .proof),
  ("a loop with ten calls and one with eleven", elevenRounds, .difference),
  ("another argument in the last round of a loop", lastArgument, .difference),
  ("a loop until g answers 0, at most ten times", untilZero, .proof),
  ("the same, at most ten times and at most nine", untilZeroSooner, .difference),
  ("a loop until g answers 0, however long", endless,
    .reason "passes the branch at 0x00001034 on the left side more than"),
  ("a loop with x calls", countedBy [], .reason "nothing limits the rounds"),
  ("a loop with x calls for x below 11", countedBy [.below 10#5 11#32], .proof),
  ("a loop with x calls and one that ends after ten, for x below 11", countedToTen [.below 10#5 11#32], .proof),
  ("a loop with x calls and one that ends after ten, for x below 12", countedToTen [.below 10#5 12#32], .difference),
  ("a call for each of five bits", forEachBit, .proof),
  ("a call for each of five bits and of four", forFourBits, .difference),
  ("other code after one answer of many", oneAnswer, .difference),
  ("g(&x) in a loop that ends when x is below 0", localInLoop, .proof),
  ("the same, and one that ends when x is up to 0", localInLoopSooner, .difference)]

/-- Whether the search ends as expected, up to the solver's answer. Lean does not check the proof here. -/
def meets (w : Workshop) (c : Calls.Claim) (expected : Expected) : IO (Bool × String) := do
  let answer ← match ← CallEquivalent.ask w c 60 with
    | .error outcome => pure outcome
    | .ok _ => pure (.proved "")
  return match answer, expected with
    | .proved _, e => (e matches .proof, "a proof")
    | .different _, e => (e matches .difference, "a difference")
    | .failed reason, .reason part => ((reason.splitOn part).length > 1, reason)
    | .failed reason, _ => (false, reason)

/--
Pairs with one call, and whether there is a question for the solver. `look` gives the reason for a pair without one
before `callProblem` is asked, so the table does not show what `callProblem` itself says.
-/
def questions : List (String × Calls.Claim × Bool) := [
  ("64 bytes of stack where the right side and g take 64", withStack 64, true),
  ("63 bytes of stack where the right side and g take 64", withStack 63, false),
  ("47 bytes of stack where the left side and g take 48", withStack 47, false),
  ("a called function that needs more stack than there is", deepCall, false),
  ("a stack pointer that is no multiple of 16 at the call", unaligned, false),
  ("a called function that gets memory", otherVariable, true),
  ("a compared function that gets memory", scratchByte, true),
  ("a branch", constantOfTwo, true),
  ("a call on one side only", leftOut, true)]

def suite : Suite where
  name := "prove code with calls"
  run _ := IO.FS.withTempDir fun dir => do
    let w ← Workshop.setUpCalls dir twice
    let asked := questions.map fun (label, c, expected) =>
      check s!"{label}: there should be {if expected then "a" else "no"} question for the solver" <|
        (Matchmark.Prove.Sat.callProblem c CallDifferent.steps 8 []).isSome == expected
    let answers ← table.mapM fun (label, c, expected) => do
      let (met, answer) ← meets w c expected
      let wanted := match expected with
        | .proof => "a proof"
        | .difference => "a difference"
        | .reason part => s!"a reason with \"{part}\""
      return check s!"{label}: {wanted} was expected, and the answer was: {answer}" met
    return .all (asked ++ answers)

end Tests.CallEquivalent
