import Uniform2754HighSourceOrderedEventOrdBellmanHere
import Uniform2754HighSourceOrderedEventOrdBellmanAway

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable (k : Fin 3) (x : Ticket) (a : ℕ) (V : Table)
  (H K : Ticket → Prop) (pat : Pat)

/-- Any group of full histories at block entry remains a group at later dates. -/
theorem logEvent.later {a t : ℕ} (h : logEvent k x H K a) (ht : a ≤ t) :
    logEvent k x H K t :=
  ⟨h.1,fun z hz y hy => h.2 z hz y (log_prefix k x H z hy ht)⟩

theorem day_le (hv : Rows k a V pat) (hr : ranksOnly H) (hw : matchesPat x a H pat)
    (hk : logEvent k x H K a) (d : Fin 4) (ht : a+d.val < 46) :
    weight K (score k x a V (d.val+1)) ≤ weight K (score k x a V d.val) := by
  apply log_sum k x K (t := a+d.val)
  intro z hz
  rw [sublog_eq k x H K (logEvent.later k x H K hk (Nat.le_add_right a d.val)) hz]
  by_cases ho : onS k x z (a+d.val)
  · exact here_step k x a V H z d pat hv hr hw ht ho
  exact away_step k x a V H z d hv hr ht ho

theorem block_le (hv : Rows k a V pat) (hr : ranksOnly H) (hw : matchesPat x a H pat)
    (hk : logEvent k x H K a) (ht : a+4 ≤ 46) :
    weight K (score k x a V 4) ≤ weight K (score k x a V 0) := by
  suffices ∀ n ≤ 4, weight K (score k x a V n) ≤ weight K (score k x a V 0) from
    this 4 le_rfl
  intro n
  induction n with
  | zero => exact fun _ => le_rfl
  | succ n ih =>
    intro hn
    exact (day_le k x a V H K pat hv hr hw hk ⟨n,hn⟩ (by change a+n < 46; omega)).trans
      (ih (by omega))

theorem fixed_block (hv : Rows k a V pat) (hr : ranksOnly H) (hw : matchesPat x a H pat)
    (hk : logEvent k x H K a) (ht : a+4 ≤ 46) (c : Bool)
    (hc : ∀ y, K y → decide (onS k x y a) = c) :
    weight K (score k x a V 4) ≤ probability K * V 0 (fun _ => false) c := by
  apply (block_le k x a V H K pat hv hr hw hk ht).trans
  apply le_of_eq
  apply fixed_value
  intro y hy
  have hm : board k x a 0 y = fun _ => false := by
    funext i
    simp [board,hist]
  rw [score,hm,Nat.add_zero,hc y hy]

#print axioms fixed_block
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
