import LateDirectDirectory
import LateDirectRootRun

namespace Uniform2754.LateProduct.Fast.Bank.Run.Shared

def day (n b : Nat) (words : Nat → Nat) (c : Nat) :=
  Pass (Span.scan Span.terminalLevels n (4*b+c) (words c)) (n+1)

structure Paid (n b : Nat) (A : Charges) (words : Nat → Nat) : Prop where
  first : day n b words 0
  second : day n b words 1
  third : day n b words 2
  fourth : day n b words 3
  other : Pass (testOther (Span.rounded Span.terminalLevels n b words) rates A b n) (n+1)
  kept : Pass (testKept (Span.rounded Span.terminalLevels n b words) rates A key indexMap b n) A.size

def assemble (n : Nat) (slots : Nat → Frame) (A : Nat → Charges) : Tape :=
  ⟨2^4096,key,slots,fun b => (A b).book key indexMap b n⟩

structure Receipts (n : Nat) (A : Nat → Charges) (f g h : Nat → Nat) : Prop where
  eight : Paid n 8 (A 8) f
  nine : Paid n 9 (A 9) g
  ten : Paid n 10 (A 10) h

structure Checked (T : Tape) (n u N : Nat) : Prop where
  root : start T rates u n N = true
  one : PagePass T rates u 1 n
  two : PagePass T rates u 2 n
  three : PagePass T rates u 3 n
  four : PagePass T rates u 4 n
  five : PagePass T rates u 5 n
  six : PagePass T rates u 6 n
  seven : PagePass T rates u 7 n
  eight : PagePass T rates u 8 n
  nine : PagePass T rates u 9 n
  ten : PagePass T rates u 10 n

def Load (n u N : Nat) :=
  ∃ slots A f g h, Receipts n A f g h ∧ Checked (assemble n slots A) n u N

end Uniform2754.LateProduct.Fast.Bank.Run.Shared
