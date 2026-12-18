import Uniform2754ChainPrefixProofUnsigned

import Uniform2754ChainRepairGapClipGrow
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
variable {n : ℕ}


namespace Mixed.Ending
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
variable {u c : ℕ} {b : Fin 11} {g : Fin n → Status}
    {f : Bits 4} {w : Window}




variable {Y : Pay}


open _root_.Alias29.Radix
variable {N : ℕ}

structure Balanced (N R : ℕ) (F : Bool → ℕ → ℕ) (a : Fin (N+1) → ℕ) : Prop where
  fits : ∀ q, F q 1 < R
  digits : ∀ j : Fin (N+1), unpack R (F false R) j.val = a j + unpack R (F true R) j.val

theorem balancedEval {F : Bool → ℕ → ℕ} {a : Fin (N+1) → ℕ} {R : ℕ}
    (h : Balanced N R F a) (deg : ∀ q, PackedTo N (F q)) (x : ℕ) :
    (F false x:ℚ) - (F true x:ℚ) = ∑ j, (a j:ℚ)*(x:ℚ)^j.val := by
  have expand (q : Bool) := (deg q).read (h.fits q) x
  rw [expand,expand,←sum_sub_distrib,←Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro j _
  rw [h.digits j,Nat.cast_add,add_mul,add_sub_cancel_right]

theorem tableOK {k : ℕ} {i : Bool} {A : RateTable N}
    (hn : n ≤ N) (r : ℕ → ℕ → Bool → ℕ)
    (h : ∀ e l, k+e+l ≤ n → ∀ flag,
      Balanced N (r e l flag) (unsigned b c u k i (fun a => if a then l else e) flag)
        (A e l flag)) :
    Represents N n b c u k i A := by
  intro e l he flag t
  let p := fun a : Bool => if a then l else e
  have sz : populationSize k p = k+e+l := rfl
  have eq := balancedEval (h e l he flag)
    (fun q => (unsignedDegree b c u k i p flag q).weaken (he.trans hn)) t.val
  rw [panelPartialEq,unsignedDiff,Int.cast_sub,Int.cast_natCast,Int.cast_natCast,eq,sum_div]
  apply sum_congr rfl
  intro s _
  rw [div_mul_eq_mul_div] <;> rfl

#print axioms tableOK
end Mixed.Ending
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
