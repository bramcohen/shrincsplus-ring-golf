import Uniform2754PairedLowMono
namespace Alias29.PairLite.Tape.P1
open FastRows Finset
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

/-- A larger checked raw price can be used instead of an exact replay. -/
theorem layerLe {q D m V : ℕ} {B E : Rates} {C : Columns} {K : Program}
    (hm : m≤10) (e : Below (play K q D m) B)
    (p : Below (step registered 16 (10-m) q D B) E)
    (h : ∀ x : Fin 9, test E C x.val 1 = true)
    (w : wideTest q E V = true) :
    Below (play (slot K (10-m) C) q D (m+1)) (layer q E C V) := by
  have y : play (slot K (10-m) C) q D m = play K q D m := by
    apply extPlan
    intro j hj
    rw [slot,if_neg (by omega)]
  rw [layer,memoEq,packed,memoEq,checkLookup h,carryEq w,play,y]
  simp only [slot,if_true]
  exact keepMono _ fun a b c d f g => le_trans (stepMono e _ _ _ _ a b c d f g) (p ..)

theorem priceBound (u b q D f k x y z : ℕ) (B : Rates) (U : ℕ → ℕ)
    (p : ∀ d, D ≤ d → d≤q-k-size x → tailCost registered u b B f k d ≤ U d) :
    price registered u b q D B f k x y z ≤
      let n := q-k-size x
      let M := localMass u b n y z
      let R := 1+M 1 1
      let L := M (R^(D+1)) (R^D)
      let H := M R R
      bottom (den u b) (fun d => if d<D then
          acc (fun e => (L / R^(D*d+e) % R) *
            charge registered u b B false false f k x (clipped n d y) d e) (d+1)
        else (H / R^d % R) * U d) n := by
  unfold price
  apply bottomMono
  intro d hd
  split
  · exact le_rfl
  exact Nat.mul_le_mul_left _ (p d (by omega) hd)
#print axioms layerLe
#print axioms priceBound
end Alias29.PairLite.Tape.P1
