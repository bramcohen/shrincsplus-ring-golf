import Alias29PinEndRun
import Alias29PinTMenu
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial
open Contacts Finset Paired PhysicalRanks
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 7500
variable {X : Type} {p : X → Path} {S T : Finset X} {M : ℚ} {w : Path}
    {u : ℕ} {key : X → Fin u} {g : Status}
def extendedSite (p : Path) (c : Column) (t : ℕ) :=
  if t≤44 then p.site t else step (p.site 44) c.1
theorem endMark (hw : (w.site 0).val < u)
    (old : Paired.History p key w S 9 M g) (sub : T ⊆ S)
    {t : ℕ} (l : 36 ≤ t) {c : Column}
    (e : ∀ x ∈ T, ∀ y ∈ T, extendedSite (p x) c t=extendedSite (p y) c t) :
    (T.card:ℚ) ≤ M * startPin u 9 (min t 44) g := by
  have z : ∃ y, ∀ x ∈ T, (p x).site (min t 44)=y := by
    by_cases h : T.Nonempty
    · obtain ⟨y,hy⟩ := h
      refine ⟨(p y).site (min t 44),fun x hx => ?_⟩
      have k := e x hx y hy
      by_cases q : t ≤ 44
      · simpa only [extendedSite,if_pos q,min_eq_left q] using k
      rw [min_eq_right (by omega : 44 ≤ t)]
      simp only [extendedSite,if_neg q] at k
      exact singleStep k
    exact ⟨w.site 44,fun x hx => (h ⟨x,hx⟩).elim⟩
  obtain ⟨_,hz⟩ := z
  exact sparseCount (initialPin hw old sub (readyLate old (by omega)) (min_le_right _ _) hz)
#print axioms endMark
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial
