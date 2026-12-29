import Uniform2752InteriorBandBins

/-! An erasure table may be built by a forward pass on integer
counts. Testing its rows against any function recovers Large.bins. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large
open Finset
set_option autoImplicit false

def pushAge (f : ℕ → ℚ) (s : ℕ) :=
  15 * f (min 128 (s+16)) + 31 * f (min 128 (s+8)) + 63 * f (min 128 (s+4))

theorem push_eq (f : ℕ → ℚ) (i s : ℕ) :
    bins f (i+1) s = bins (pushAge f) i s := by
  induction i generalizing s with
  | zero =>
    rw [bins_step,bins,bins,bins,bins,pushAge]
    have sat (a : ℕ) : min 128 (min 128 s + a) = min 128 (s+a) := by omega
    have again (a : ℕ) : min 128 (min 128 a) = min 128 a := by omega
    simp only [again,sat]
  | succ i ih =>
    rw [bins_step,bins_step (pushAge f)]
    simp only [ih]

def testRow (v : ℕ → ℕ) (f : ℕ → ℚ) := ∑ d ∈ range 129, (v d : ℚ) * f d

structure Erasures (v : ℕ → ℕ → ℕ) : Prop where
  start : ∀ d < 129, v 0 d = if d = 0 then 1 else 0
  step : ∀ i, ∀ d < 129, v (i+1) d = ∑ s ∈ range 129, v i s *
    ((if min 128 (s+16) = d then 15 else 0) +
      (if min 128 (s+8) = d then 31 else 0) +
      (if min 128 (s+4) = d then 63 else 0))

theorem Erasures.eval {v : ℕ → ℕ → ℕ} (e : Erasures v) (i : ℕ) (f : ℕ → ℚ) :
    testRow (v i) f = bins f i 0 := by
  induction i generalizing f with
  | zero =>
    rw [testRow,bins,sum_congr rfl (fun d hd => congrArg (fun n : ℕ => (n : ℚ) * f d)
      (e.start d (mem_range.mp hd)))]
    simp
  | succ i ih =>
    rw [push_eq,← ih,testRow,testRow]
    rw [sum_congr rfl (fun d hd => congrArg (fun n : ℕ => (n : ℚ) * f d)
      (e.step i d (mem_range.mp hd)))]
    simp only [Nat.cast_sum,sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun s _ => ?_
    have mem (a : ℕ) : min 128 (s+a) ∈ range 129 := mem_range.mpr (by omega)
    simp [mul_add,add_mul,sum_add_distrib,ite_mul,mul_ite,mem,pushAge,mul_assoc]

#print axioms Erasures.eval
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large
