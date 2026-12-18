import Uniform2754ChainPrefixProofIdle
import Uniform2754ChainPrefixProofCanonical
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


variable {N : ℕ}

def factors (N : ℕ) (b : Fin 11) (c u k : ℕ) (i : Bool) (p : Bool → ℕ)
    (X : ℚ) :=
  ∑ d : Mask, Masks.ind (fits c d) * profile b c u k d (needMask i d) X p

def finitePrice (N : ℕ) (b : Fin 11) (c u k : ℕ) (i : Bool) (p : Bool → ℕ)
    (v : Fin (N+1) → ℚ) :=
  ∀ t : Fin (N+1), factors N b c u k i p t.val =
    ∑ s, v s * (t.val:ℚ)^s.val

theorem readPrice (y : ℕ → ℕ → ℚ) (b : Fin 11) (c u k : ℕ) (i : Bool)
    (p : Bool → ℕ) (v : Fin (N+1) → ℚ) (h : finitePrice N b c u k i p v)
    (ha : k+p false+p true ≤ N) :
    scan (canonical N (fun _ => y)) b c u k i p =
    ∑ s, v s * y (k+p false+p true) s.val := by
  let E := canonical N (fun _ => y)
  let a := k+p false+p true
  have e (d : Mask) (t : Fin (N+1)) :
      E.factor (needMask i d) t a = E.factor ∅ t a := rfl
  change scan E b c u k i p = _
  unfold scan
  simp only [← show a = k+p false+p true from rfl,e,mul_sum]
  rw [sum_comm]
  have step (t : Fin (N+1)) :
      (∑ d : Mask, Masks.ind (fits c d) *
        (E.factor ∅ t a * profile b c u k d (needMask i d) (E.base t) p)) =
        ∑ s, v s * (E.factor ∅ t a * E.base t ^ s.val) := by
    simp_rw [mul_left_comm (Masks.ind _) (E.factor ∅ t a)]
    rw [←mul_sum]
    change E.factor ∅ t a * factors N b c u k i p t.val = _
    rw [h t,mul_sum]
    exact sum_congr rfl fun s _ => mul_left_comm _ _ _
  simp_rw [step]
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  rw [←mul_sum,←E.exactAt ∅ a s.val ha (by omega)]

#print axioms readPrice
end Mixed.Ending
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
