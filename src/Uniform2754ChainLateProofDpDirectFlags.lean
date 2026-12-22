import Init
namespace Uniform2754.DirectKernel

/-- A compact set of slots. The support check uses only one bit per slot. -/
def flags (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => if p n then flags p n ||| 2^n else flags p n

theorem inFlags {p : Nat → Bool} {s n : Nat} (h : s < n) (hp : p s = true) :
    (flags p n).testBit s = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [flags]
    by_cases e : s = n
    · subst s
      simp [hp,Nat.testBit_or]
    have prev := ih (by omega)
    split <;> simp only [Nat.testBit_or,prev,Bool.true_or]

def required (L : Nat) (a : Nat → Nat) := flags (fun q => a q != 0) L
def missing (L : Nat) (v : Nat → Nat) := flags (fun q => v q == 0) L

theorem usable {L : Nat} {a v : Nat → Nat}
    (h : required L a &&& missing L v = 0) (q : Nat) (hq : q < L) (ha : a q ≠ 0) :
    v q ≠ 0 := by
  intro hv
  have x : (required L a).testBit q = true := inFlags hq (by simp [ha])
  have y : (missing L v).testBit q = true := inFlags hq (by simp [hv])
  have z := congrArg (fun u : Nat => u.testBit q) h
  simp only [Nat.testBit_and,x,y,Nat.zero_testBit] at z
  contradiction

#print axioms usable
end Uniform2754.DirectKernel
