import Uniform2754HighSourceOrderedEventOrdBellmanTable
import Uniform2754HighSourceOrderedEventOrdBellmanValue

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable (k : Fin 3) (x : Ticket) (a : ℕ) (V : Table) (H : Ticket → Prop)
  (z : Ticket) (d : Fin 4) (pat : Pat)

def matchesPat : Prop :=
  ∀ y, H y → ∀ i : Fin 4, decide (Event.digits x (a+i.val) ≤ Event.digits y (a+i.val)) = pat i

theorem here_value (hw : matchesPat x a H pat) {y : Ticket}
    (h : sameLog k x H z (a+d.val) y) (ho : onS k x z (a+d.val)) :
    let W := nextValue V d (board k x a d.val z)
    score k x a V (d.val+1) y = 0 +
      (if Event.turn y (a+d.val) = !(Event.turn x (a+d.val)) then W true false else 0) +
      (if Event.turn y (a+d.val) = Event.turn x (a+d.val) then W (pat d) true else 0) := by
  have hs := (h.2.2 _ le_rfl).mpr ho
  rw [score_next,board_eq k x a h]
  by_cases hf : Event.turn y (a+d.val) = Event.turn x (a+d.val)
  · have ha : onS k x y (a+d.val+1) := geo_follow k x y _ hs hf
    have e : decide (resolves k x y (a+d.val)) = pat d := by
      simp only [resolves_follow_iff k x y _ hs hf,hw y h.1 d]
    simp [e,ha,hf]
  have hd : Event.turn y (a+d.val) = !(Event.turn x (a+d.val)) := by
    revert hf
    cases Event.turn y (a+d.val) <;> cases Event.turn x (a+d.val) <;> decide
  have hn : ¬onS k x y (a+d.val+1) := (geo_diverge k x y _ hs hd).2
  have hp := resolves_diverge k x y _ hs hd
  simp [hp,hn,hd]

theorem here_bound
    (hv : ∀ m, (nextValue V d m true false + nextValue V d m (pat d) true)/2 ≤ V d.val m true)
    (hr : ranksOnly H) (hw : matchesPat x a H pat)
    (ht : a+d.val < 46) (ho : onS k x z (a+d.val)) :
    let K := sameLog k x H z (a+d.val)
    weight K (score k x a V (d.val+1)) ≤ weight K (score k x a V d.val) := by
  let m := board k x a d.val z
  let K := sameLog k x H z (a+d.val)
  have e : ∀ y, K y → score k x a V d.val y = V d.val m true := by
    intro y h
    rw [score_eq k x a V h]
    simp [score,m,ho]
  have he := log_exposed k x H z hr ht.le
  let W := nextValue V d m
  have hp := value_parts K (score k x a V (d.val+1))
    (fun y => Event.turn y (a+d.val) = !(Event.turn x (a+d.val)))
    (fun y => Event.turn y (a+d.val) = Event.turn x (a+d.val))
    0 (W true false) (W (pat d) true) (by
      intro y h
      rw [here_value k x a V H z d pat hw h ho]
      by_cases h1 : Event.turn y (a+d.val) = !(Event.turn x (a+d.val)) <;>
        by_cases h2 : Event.turn y (a+d.val) = Event.turn x (a+d.val) <;>
        simp [h1,h2,W,m])
  rw [turnExact he ht,turnExact he ht] at hp
  apply hp.le.trans
  apply le_trans _ (fixed_value K _ _ e).symm.le
  apply le_trans _ (mul_le_mul_of_nonneg_left (hv m) (probNN K))
  change probability K * 0 + probability K * _ * _ + probability K * _ * _ ≤ _
  unfold W
  exact le_of_eq (by ring)

theorem here_step (hv : Rows k a V pat) (hr : ranksOnly H) (hw : matchesPat x a H pat)
    (ht : a+d.val < 46) (ho : onS k x z (a+d.val)) :
    let K := sameLog k x H z (a+d.val)
    weight K (score k x a V (d.val+1)) ≤ weight K (score k x a V d.val) :=
  here_bound k x a V H z d pat (hv.here d) hr hw ht ho

#print axioms here_step
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
