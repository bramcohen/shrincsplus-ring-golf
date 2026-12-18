import Alias29GridBill
import Alias29SafetyBundle
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts PhysicalRanks Paths RateAudit Batch _root_.Alias29
noncomputable section
set_option maxHeartbeats 2700000
set_option maxRecDepth 18000
theorem actualStep {H : Type} [Fintype H] [DecidableEq H] {b u : ℕ}
    (hu : Width u) (hb : b < 11) (hq : Fintype.card H ≤ 28)
    (hs : ∀ v, Width v → VerifiedSize v (Fintype.card H)) :
    Step H u b (price u (Fintype.card H) b) (price u (Fintype.card H) (b+1)) := by
  intro g o r hr
  have broad := underBroad o hu hb hq r
  have off : validTag o.count.k (fun _ _ => false) := fun _ _ _ => rfl
  rw [price,if_neg (show b≠11 by omega)]
  split
  next e =>
    by_cases small : precise u (Fintype.card H) b o.count r ≤ envelope u (Fintype.card H) b o.count
    · rw [min_eq_left small]
      have valid := actionValid (Fintype.card H) b o.count
      refine ⟨_,valid,?_⟩
      refine (widthMono o hu hb hq _ valid (price u (Fintype.card H) (b+1)) (posPrice u _ _) r).trans ?_
      rw [precise,wordBill u hb (countFits (soundOverlay o) hq)]
      have h := gridBill o (firstValid hu b) hb hq (hs _ (firstValid hu b)) e r hr
      rw [futureSame] at h
      exact h
    rw [min_eq_right (le_of_not_ge small)]
    exact ⟨_,off,broad⟩
  exact ⟨_,off,broad⟩
theorem certifiedFromSizes (hs : ∀ i : Fin 28, SizeBundle (i.val+1)) : Certified candidatePlan := by
  apply planFromSteps
  intro k i b hb
  unfold candidatePlan
  have h := @actualStep (Fin (i.val+1)) _ _ b (Event.width k) (widthOK k) hb (by rw [Fintype.card_fin];omega) (by
    rw [Fintype.card_fin]
    exact fun _ hu => bundleVerified (hs i) hu)
  rw [Fintype.card_fin] at h
  exact @h
#print axioms certifiedFromSizes
end
end Short2755.Primary.RootGame.Alias29.Reentry
