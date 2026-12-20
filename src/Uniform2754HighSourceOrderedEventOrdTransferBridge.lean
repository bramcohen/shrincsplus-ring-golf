import Uniform2754HighSourceOrderedEventOrdTransferOpening
import Uniform2754HighSourceOrderedEventOrdTransferJoint
import Uniform2754HighSourceOrderedEventOrdPinRectangle

/-! Specialize the local comparisons to the actual word parameters. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
open Finset RunChain
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
namespace ForestCert.WordDP
open ForestMass ForestJoint RequestForest
variable (large wide z : Bool) (w : ℕ → Bool) (path : ℕ → Site)
local notation "P" => parameters large wide z
local notation "R" => fullRoots path w
local notation "Q" => ((Forest.FPar.q P) : ℚ)
local notation "r" => rowR (Forest.FPar.u P) (Forest.FPar.z P)
local notation "F" => Frow (ForestMass.weight P)
local notation "A" => rowA P
local notation "B" => rowB P
local notation "S" => table Q r F R A B 46
local notation "e" => bearing Q r F R B S

structure RowCertificate where
  chain : RequestChain RequestRow
  visible : ∀ x, chain.visible x = x.marks
  prices : chain.Prices 34
  empty : chain.EmptyRoute 34
  fit : prices.bound ≤ 26/21
  compare : ∀ Y ∈ middle R 46 36, Comparisons R B (pinsOf 0 Y) e chain (readDay Y)

private theorem compare_bound {N : ℕ} (roots : ℕ → Slice) (b : ℕ → ℚ)
    (field : ForestMass.Field) (D : RequestChain RequestRow)
    (hr : ∀ s, roots s = ∅ ∨ ∃ x, roots s = {x})
    (he : ∀ t x, 0 ≤ field t x) (hb : ∀ s, 0 ≤ b s)
    (hv : ∀ x, D.visible x = x.marks)
    (h : ∀ Y ∈ middle roots N 36, Comparisons roots b (pinsOf 0 Y) field D (readDay Y)) :
    ∀ Y ∈ middle roots N 36,
      ForestJoint.joint roots b (pinsOf 0 Y) field 46 ≤ D.mass 34 (readDay Y) := by
  intro Y hy
  have hs : ∀ p ∈ pinsOf 0 Y, 10 ≤ p.1 ∧ p.1 ≤ 45 := by
    rintro ⟨t,x⟩ hm
    exact ((PinFlow.Route.in_rectangle roots t x).mp
      (PinFlow.Route.pins_in_rectangle roots (Y := Y) hy hm)).1
  exact (local_of_comparisons roots b (pinsOf 0 Y) field D (readDay Y) hr he hb hs hv (h Y hy)).bound

def RowCertificate.witness (D : RowCertificate large wide z w path) :
    TransferWitness large wide z w path RequestRow := by
  refine ⟨D.chain,D.prices,D.empty,D.fit,?_⟩
  have hr : ∀ s, R s = ∅ ∨ ∃ x, R s = {x} := by
    intro s
    unfold fullRoots
    split
    · exact Or.inr ⟨_,rfl⟩
    · exact Or.inl rfl
  have ha : ∀ s, 0 ≤ A s := fun _ => le_max_right _ _
  have hb : ∀ s, 0 ≤ B s := fun _ => le_max_right _ _
  have he : ∀ t x, 0 ≤ e t x :=
    bearing_nonneg (rateOK large wide z) hb (table_nonneg (rateOK large wide z) ha hb 46)
  exact compare_bound (N := 46) R B e D.chain hr he hb D.visible D.compare

theorem joint_target_of_rows
    (rows : ∀ (l u f : Bool) (v : ℕ → Bool), v 9 = true →
      Nonempty (RowCertificate l u f v (Reflect.path v))) :
    JointTarget := by
  apply joint_target_of_transfer
  intro l u f v hv
  obtain ⟨D⟩ := rows l u f v hv
  exact ⟨RequestRow,⟨D.witness l u f v _⟩⟩

#print axioms joint_target_of_rows
end ForestCert.WordDP
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
