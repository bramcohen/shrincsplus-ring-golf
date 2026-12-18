import Alias29CandidatePlan
import Alias29SizeTest
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts Paths _root_.Alias29
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000
def soundCount (q : ℕ) (s : Count) :=
  s.k+s.x+s.y+s.z ≤ q ∧ s.tx ≤ s.x ∧ s.ty ≤ s.y ∧ s.tz ≤ s.z ∧
  s.tx≤1 ∧ s.ty≤1 ∧ s.tz≤1
theorem soundOverlay {H : Type} [Fintype H] [DecidableEq H] {g : H → Stage} {b : ℕ}
    (o : Overlay b g) : soundCount (Fintype.card H) o.count := by
  have a : group b 1 g ⊆ univ \ centers g := by
    intro j hj
    have h := (mem_filter.mp hj).2
    simp [centers,←Stage.atZero (o.past j),h]
  have c : group b 2 g ⊆ (univ \ centers g) \ group b 1 g := by
    intro j hj
    have h := (mem_filter.mp hj).2
    simp [centers,group,←Stage.atZero (o.past j),h]
  have d : o.z ⊆ ((univ \ centers g) \ group b 1 g) \ group b 2 g := by
    intro j hj
    have h := o.older j hj
    simp [centers,group,←Stage.atZero (o.past j)]
    omega
  refine ⟨?_,card_le_card (filter_subset ..),card_le_card (filter_subset ..),card_le_card o.member,
    o.oneX,o.oneY,o.oneZ⟩
  have e := card_le_card d
  have i := card_le_card c
  have l := card_le_card a
  have := card_le_univ (centers g)
  rw [card_sdiff_of_subset c] at e
  rw [card_sdiff_of_subset a] at e i
  rw [card_sdiff_of_subset (subset_univ _),card_univ] at e i l
  simp only [Overlay.count];omega
theorem countFits {q : ℕ} {s : Count} (h : soundCount q s) (hq : q≤28) : s.fits := by
  unfold soundCount at h;unfold Count.fits;omega
def action (q b : ℕ) (s : Count) (t i : ℕ) : Bool :=
  decide (b≥8 ∧ t<7 ∧ s.k≠0 ∧ i≠0 ∧ i<t ∧ t+s.x+min s.y (q-t-s.x)<11)
theorem actionValid (q b : ℕ) (s : Count) : validTag s.k (action q b s) := by
  intro t i h
  unfold action;rw [decide_eq_false_iff_not];omega
theorem nextEligible {q b t i v : ℕ} {s : Count} (h : soundCount q s) (e : eligible b s)
    (ht : t+s.x ≤ q) (hl : t+s.x+min s.y (q-t-s.x)<11) (hi : i ≤ t)
    (hv : v=0 ∨ (v=1 ∧ 8≤b ∧ i<t)) :
    eligible (b+1) (s.next q t i v) ∧ soundCount q (s.next q t i v) := by
  unfold soundCount at *
  unfold eligible at *
  simp only [Count.next]
  omega
theorem wordOfShape {q j : ℕ} {z : Count} {F : ℕ → ℕ}
    (h : soundCount q z) (e : eligible j z) (hj : j < 11) (f : Integer.shapeSafe q j F) :
    Integer.fitsWord (F z.loc) := by
  unfold soundCount at h;unfold eligible at e
  have tz : z.tz=0 := by omega
  rw [Count.loc,tz]
  exact f z.z (by split <;> omega) z.y (by split <;> omega) z.x (by omega)
    z.k (by omega) z.tx (by split <;> omega) z.ty (by split <;> omega)
#print axioms wordOfShape
#print axioms nextEligible
end
end Short2755.Primary.RootGame.Alias29.Reentry
