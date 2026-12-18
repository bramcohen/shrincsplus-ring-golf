import Uniform2754OrdinaryHistoryProbeSeamBasic
import Uniform2754OrdinaryHistoryProbeSeamUnique
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

variable {X : Type} {p : X → Path} {w : Path} {U T : Finset X}
  {A : Bool → ℚ} {n : ℕ} {y : Site}

def tailBits (a : Path) (n : ℕ) : Fin (8-n) → Bool := fun i => a.dir (36+n+i.val)

theorem columnCap (h : Law p w U A) (front : frontier w n y) (b : Fin (8-n) → Bool)
    (c : PhysicalRanks.Column) (sub : T ⊆ U)
    (hit : ∀ x ∈ T,extendedSite (p x) c (36+n)=y ∧ tailBits (p x) n=b) :
    (T.card:ℚ) ≤ A true / 2^(8-n) := by
  rw [le_div_iff₀ (by positivity)]
  rcases T.eq_empty_or_nonempty with e|⟨v,hv⟩
  · rw [e,card_empty,Nat.cast_zero,zero_mul]
    exact h.base.low _
  by_cases k : n≤8
  · have same : ∀ a ∈ T,(p a).site (36+n)=y := by
      intro a ha
      simpa only [extendedSite,if_pos (by omega : 36+n≤44)] using (hit a ha).1
    rw [show 8-n=44-(36+n) by omega]
    apply h.point n k y (Or.inr front) T sub ⟨v,hv⟩ same T (Subset.refl _)
    intro a ha a' ha'
    refine ⟨rfl,?_⟩
    intro i li ui
    let j : Fin (8-n) := ⟨i-(36+n),by omega⟩
    have e := congrFun ((hit a ha).2.trans (hit a' ha').2.symm) j
    simpa only [tailBits,j,Nat.add_sub_of_le li] using e
  have same : ∀ a ∈ T,(p a).site (36+8)=(p v).site 44 := by
    intro a ha
    have e := (hit a ha).1.trans (hit v hv).1.symm
    simp only [extendedSite,if_neg (by omega : ¬36+n≤44)] at e
    exact singleStep e
  rw [show 8-n=0 by omega,pow_zero,mul_one]
  exact sparseCount (h.point 8 le_rfl _ (Or.inl rfl) _ sub ⟨v,hv⟩ same)
#print axioms columnCap
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
