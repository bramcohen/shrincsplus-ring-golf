import Uniform2754HighSourceOrderedEventOrdFrontBounds
import Uniform2754HighSourceOrderedEventOrdBellmanHere
import Uniform2754HighSourceOrderedEventOrdBellmanAway

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable (k : Fin 3) (x : Ticket) (a : ℕ) (pat : Pat) (p : Fin 4) (V : Table)
  (H : Ticket → Prop) (z : Ticket) (d : Fin 4)

theorem away_front (hv : FrontRows k a pat p V) (hr : ranksOnly H)
    (ht : a+d.val < 46) (ho : ¬onS k x z (a+d.val)) :
    let K := sameLog k x H z (a+d.val)
    weight K (score k x a V (d.val+1)) ≤ frontFactor p d * weight K (score k x a V d.val) := by
  let m := board k x a d.val z
  let K := sameLog k x H z (a+d.val)
  have e : ∀ y, K y → score k x a V d.val y = V d.val m false := by
    intro y h
    rw [score_eq k x a V h]
    simp [score,m,ho]
  have hc := actual_rates k x H z hr ht ho
  let W := nextValue V d m
  have hp := upper_parts K (score k x a V (d.val+1))
    (fun y => resolves k x y (a+d.val)) (fun y => onS k x y (a+d.val+1))
    (W false false) (W true false) (W false true) (dailyRate k (a+d.val))
    hc.1 hc.2 (fun _ h => away_value k x a V H z d h ho)
  have hn : ∀ b c, 0 ≤ W b c := fun b c => hv.nn _ d.isLt _ _
  have hf := front_row k (a+d.val) p d (W false false) (W true false) (W false true)
    (hn _ _) (hn _ _) (hv.hit d m) (hv.entry d m)
  have hq := hf.trans (mul_le_mul_of_nonneg_left (hv.away d m)
    (le_trans zero_le_one (factor_ge p d)))
  apply (hp.trans (mul_le_mul_of_nonneg_left hq (probNN _))).trans
  change _ ≤ frontFactor p d * weight K (score k x a V d.val)
  rw [fixed_value K _ _ e,mul_left_comm]

theorem front_step (hv : FrontRows k a pat p V) (hr : ranksOnly H)
    (hw : matchesPat x a H pat) (ht : a+d.val < 46) :
    let K := sameLog k x H z (a+d.val)
    weight K (score k x a V (d.val+1)) ≤ frontFactor p d * weight K (score k x a V d.val) := by
  by_cases ho : onS k x z (a+d.val)
  · apply (here_bound k x a V H z d pat (hv.here d) hr hw ht ho).trans
    apply le_mul_of_one_le_left _ (factor_ge p d)
    rw [fixed_value _ _ _ (fun _ h => score_eq k x a V h)]
    exact mul_nonneg (probNN _) (hv.nn _ (by omega) _ _)
  exact away_front k x a pat p V H z d hv hr ht ho

#print axioms front_step
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
