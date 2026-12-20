import Uniform2754IncompleteTerminalExtensions
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace Terminal
local instance : DecidableEq Role := Classical.typeDecidableEq _
set_option synthInstance.maxHeartbeats 140000
variable {X : Type}

theorem roleBoxes (p : ℕ → ℚ≥0 × ℚ≥0) (S U : Finset (Fin n))
    (A : Finset X) (E : X → Shape n) (opts : Fin n → Finset Role) (fees : Fin n → ℚ)
    (mem : ∀ a ∈ A, ∀ i ∈ S, (E a).2 i ∈ opts i)
    (inj : ∀ a ∈ A, ∀ b ∈ A, (∀ i ∈ S, (E a).2 i = (E b).2 i) → a = b)
    (cost : ∀ i ∈ S, ∑ v ∈ opts i, unitFee p (decide (i ∈ U)) v ≤ fees i) :
    ∑ a ∈ A, rowFee p S U (E a) ≤ ∏ i ∈ S, fees i := by
  let menus := fun i : S => opts i.val
  let f := fun (i : S) (v : Role) => unitFee p (decide (i.val ∈ U)) v
  let g := fun a (i : S) => (E a).2 i.val
  have pos (i : S) (v : Role) : 0 ≤ f i v := by
    unfold f unitFee
    split <;> positivity
  have le : (∏ i : S, ∑ v ∈ menus i, f i v) ≤ ∏ i ∈ S, fees i := by
    rw [prod_subtype S (fun i => Iff.rfl)]
    exact prod_le_prod (fun i _ => sum_nonneg fun v _ => pos i v)
      (fun i _ => cost i i.property)
  rw [prod_univ_sum] at le
  have injective : Set.InjOn g (↑A : Set X) := by
    intro a ha b hb e
    exact inj a ha b hb (fun i hi => congrFun e ⟨i,hi⟩)
  have sub : A.image g ⊆ Fintype.piFinset menus := by
    intro v hv
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
    exact Fintype.mem_piFinset.mpr (fun i => mem a ha i i.property)
  refine le_trans ?_ ((sum_le_sum_of_subset_of_nonneg sub (fun v _ _ =>
    prod_nonneg (fun i _ => pos i (v i)))).trans le)
  rw [sum_image injective]
  apply sum_le_sum
  intro a _
  rw [rowFee,prod_subtype S (fun i => Iff.rfl)]

#print axioms roleBoxes
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
