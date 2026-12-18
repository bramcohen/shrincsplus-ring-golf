import Uniform2754HighSourceOrbitPolicy
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.HighSourceQuota
open Finset Contacts Cover PhysicalRanks Paired Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
variable {I : Type} [Fintype I] [DecidableEq I] {a : I → Path} {w : Path}
    {R : Ranks I} {s q z : ℕ}

theorem block (hs : s+4 ≤ 36) (hq : Fintype.card I ≤ q) (v : Wave.valid q z)
    (e : ∀ d : Fin 4, Joined (paths a) (45-(s+d.val)) (s+d.val+1) (Sibling w (s+d.val)) ∨
      covered w a R (s+d.val))
    (cost : List (Fin 4) → Finset I → ℚ)
    (endCost : ∀ A,ready a w s [] A → 1 ≤ cost [] A)
    (skip : ∀ d ds A,ready a w s (d::ds) A → covered w a R (s+d.val) →
      cost ds A ≤ cost (d::ds) A)
    (charge : ∀ d ds A,ready a w s (d::ds) A → deficit a w R s d →
      ∀ V t,Disjoint A V → Part s q z d A.card V t →
      (∀ j ∈ V,(t j).keeps s (a j) w) →
      ∃ widths, Policy (fun i => (t i).credit (depth s d A.card)) (cost (d::ds) A)
        widths V (goal q z s d A.card) q (fun S => cost ds (A ∪ S))) :
    1 ≤ cost [0,1,2,3] (busy a w s) := by
  refine slots hs hq v e cost endCost skip ?_ [0,1,2,3] (by decide) _ (start a w s _)
  intro d ds A old free V t dis part keep
  obtain ⟨xs,plan⟩ := charge d ds A old free V t dis part keep
  exact replay plan (fromPart part) ((card_le_univ V).trans hq)
#print axioms block
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.HighSourceQuota
