import Uniform2754ChainLateProofDpFunds
import Uniform2754ChainLateProofDpConcrete
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.CensusDp
open Finset
open scoped Classical
variable {D E : Type} {R : D → E → Prop} {cost : E → ℚ} {U : Finset D} {w : ℚ}
variable {n : ℕ} (j t : ℕ) (rate : ℕ → ℕ → Bool → ℚ)
    (h : Hist) (i mode : ℕ) (f : Output → ℚ)
    (P : ℕ → Finset (Fin n)) (used : Finset (Fin n))

def directTest (T : Bool → Bool → D → Prop) (d : D) :=
  ((T true true d ∨ T false true d) ∨ T false false d) ∨ T true false d

theorem fund_direct (T : Bool → Bool → D → Prop)
    (cc fc : ℚ) (rebate : Bool) (hit far join : ℚ)
    (ch : Funds R cost U w (T true true) (cc/2 * hit))
    (fh : Funds R cost U w (T false true) (fc/2 * hit))
    (fp : Funds R cost U w (T false false) (fc/2 * (if rebate then 1 else 2) * far))
    (cp : Funds R cost U w (T true false) (cc/2 * join)) :
    Funds R cost U w (directTest T) (directBill cc fc rebate hit far join) := by
  have eq : directBill cc fc rebate hit far join =
      cc/2 * hit + fc/2 * hit + fc/2 * (if rebate then 1 else 2) * far + cc/2 * join := by
    cases rebate <;> simp only [directBill,Bool.false_eq_true,if_false,if_true] <;> ring
  rw [eq]
  exact ((ch.add fh).add fp).add cp

def pairTest (a c : ℕ) (T : Fin n → Fin n → D → Prop) (d : D) :=
  ∃ l ∈ P a, ∃ q ∈ (P c).erase l, T l q d

theorem fund_pair (a c : ℕ) (T : Fin n → Fin n → D → Prop)
    (part : ∀ l ∈ P a, ∀ q ∈ (P c).erase l, Funds R cost U w (T l q)
      (laneRate rate a used (t+1) 1024 l * laneRate rate c used (t+1) 1023 q *
      f (out j t h (joined i mode) (a+c) true h.pending true 3))) :
    Funds R cost U w (pairTest P a c T) (pairLanes j t rate h i mode f P used a c) := by
  unfold pairLanes pairTest
  simp only [sum_mul]
  refine Funds.sum (P a) (fun l d => ∃ q ∈ (P c).erase l, T l q d) _ ?_
  intro l m
  exact Funds.sum ((P c).erase l) (T l) _ (part l m)

#print axioms fund_direct
#print axioms fund_pair
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.CensusDp
