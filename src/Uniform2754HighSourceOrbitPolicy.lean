import Uniform2754HighSourceOrbitTrim
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.HighSourceQuota
open Finset Contacts Cover PhysicalRanks Paired Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
variable {I : Type} [DecidableEq I] {V G : Finset I} {target limit : ℕ} {credit : I → ℕ}
    {next : Finset I → ℚ} {price : ℚ}

theorem attach (sub : G ⊆ V) (bill : Pays (V \ G) (fun S => next (G ∪ S)) price) :
    Pays V next price := by
  obtain ⟨m,pos,total,fee⟩ := bill
  apply aggregate (V \ G).powerset (fun S => G ∪ S) m _ _ total fee
  · exact fun S hs => union_subset sub ((mem_powerset.mp hs).trans sdiff_subset)
  exact fun S hs => pos S (mem_powerset.mp hs)

/-- Choices with exact groups can stop at any residual node for a fractional or free grant. -/
inductive Policy (credit : I → ℕ) (price : ℚ) :
    List ℕ → Finset I → ℕ → ℕ → (Finset I → ℚ) → Prop
  | grant {xs : List ℕ} {V : Finset I} {t l : ℕ} {f : Finset I → ℚ} : f ∅ ≤ price → Policy credit price xs V t l f
  | fraction {xs : List ℕ} {V : Finset I} {t l : ℕ} {f : Finset I → ℚ} : 0 < t →
      (∑ i∈V,min 1 ((credit i:ℚ)/t)*f {i}) ≤ price → Policy credit price xs V t l f
  | count {w : ℕ} {xs : List ℕ} {V : Finset I} {t l : ℕ} {f : Finset I → ℚ} : 0 < w →
      (∀ G ⊆ V,(∀ i∈G,credit i=w) → (∀ i∈V \ G,credit i≠w) →
        G.card ≤ min l ((t+w-1)/w) →
        Policy credit price xs (V \ G) (t-G.card*w) (l-G.card) (fun S => f (G ∪ S))) →
      Policy credit price (w::xs) V t l f

theorem replay {xs : List ℕ} (scheme : Policy credit price xs V target limit next)
    (h : trimmed V credit target) (maxCount : V.card ≤ limit) : Pays V next price := by
  induction scheme with
  | grant e => exact single (empty_subset _) e
  | fraction p fee => exact fractions credit _ p h.1 fee
  | @count w xs V t l f pos _ ih =>
    let G := V.filter fun i => credit i=w
    have sub : G ⊆ V := filter_subset _ _
    have same : ∀ i∈G,credit i=w := fun _ m => (mem_filter.mp m).2
    have off : ∀ i∈V \ G,credit i≠w := by
      intro i hi e
      exact (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,e⟩)
    obtain ⟨bound,size,trim⟩ := peel h maxCount sub same pos
    exact attach sub (ih G sub same off bound trim size)
#print axioms replay
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.HighSourceQuota
