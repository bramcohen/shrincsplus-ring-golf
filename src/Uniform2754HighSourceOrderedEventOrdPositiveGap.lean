import Uniform2754HighSourceOrderedEventInert
import Uniform2754HighSourceOrderedEventSites

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

open DepartedGeo
variable (k : Fin 3) (x y : Ticket)

def gap (d w : ℕ) : Prop :=
  ∃ E Q : ℤ, off (Event.path k y).site (Event.path k x).site d = E + 2049 * Q ∧
    ((1 ≤ E ∧ E < 2 ^ w) ∨ (-2 ^ w < E ∧ E ≤ -1))

theorem gap_step {d w : ℕ} (h : gap k x y d w) :
    gap k x y (d+1) (w+1) := by
  obtain ⟨E,Q,he,hb⟩ := h
  obtain ⟨q,hq⟩ := off_succ _ _ _ _ (site_succ k y) (site_succ k x) d
  have hy := toNat_le (Event.turn y d)
  have hx := toNat_le (Event.turn x d)
  refine ⟨2*E + (Event.turn y d).toNat - (Event.turn x d).toNat,2*Q+q,?_,?_⟩
  · rw [hq,he]
    ring
  rw [pow_succ]
  omega

theorem gap_for {d w : ℕ} (h : gap k x y d w) (n : ℕ) :
    gap k x y (d+n) (w+n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact gap_step k x y ih

theorem gap_off {d w : ℕ} (h : gap k x y d w) (hw : w ≤ 11) :
    ¬ onS k x y d := by
  intro he
  obtain ⟨E,Q,hq,hb⟩ := h
  have hp : (2 : ℤ)^w ≤ 2^11 := pow_le_pow_right₀ (by norm_num) hw
  unfold onS at he
  unfold off at hq
  rw [he] at hq
  norm_num at hp
  omega

theorem gap_miss {d w : ℕ} (h : gap k x y d w) (hw : w ≤ 10) :
    ¬ resolves k x y d := by
  intro hr
  obtain ⟨E,Q,hq,hb⟩ := h
  have hp : (2 : ℤ)^w ≤ 2^10 := pow_le_pow_right₀ (by norm_num) hw
  norm_num at hp
  have hm := resolves_site_mem k x y d hr
  have ex : ∃ b, step ((Event.path k y).site d) b = Sibling (Event.path k x) d := by
    rcases mem_union.mp hm with a|a
    · exact ⟨false,(mem_filter.mp a).2⟩
    · exact ⟨true,(mem_filter.mp a).2⟩
  obtain ⟨b,hb'⟩ := ex
  rw [sib_eq] at hb'
  obtain ⟨q,he⟩ := step_eq hb'
  have hy := toNat_le b
  have hx := toNat_le (!(Event.turn x d))
  unfold off at hq
  have hz : 2*E + (b.toNat : ℤ) - (!(Event.turn x d)).toNat = 2049*(q-2*Q) := by linarith
  generalize q - 2*Q = m at hz
  have : m = 0 := by omega
  omega

#print axioms gap_miss
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
