import Alias29ContactsPairSignedCode
import Alias29ContactsPairMatrix
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Paths Finset _root_.Alias29.CDF _root_.Alias29.Radix _root_.Alias29.PairedMatrix
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 11100

abbrev Projected := Fin 4 → Fin 10
def projVec (t : Projected) : Quad := fun i => (t i).val
def stamp (t : Quad) := t 0 + 10*t 1 + 100*t 2 + 1000*t 3
def markSlot (b : ℕ) (t : Quad) : Masks.Mask := fun i => decide (t i≤cap b)

theorem stampBound (t : Projected) : stamp (projVec t)<10000 := by
  have := (t 0).isLt;have := (t 1).isLt;have := (t 2).isLt;have := (t 3).isLt
  unfold stamp projVec;omega

theorem stampInj (t z : Projected) : stamp (projVec t) = stamp (projVec z) ↔ t=z := by
  refine ⟨fun e => ?_,fun h => by rw [h]⟩
  have := (t 0).isLt;have := (t 1).isLt;have := (t 2).isLt;have := (t 3).isLt
  have := (z 0).isLt;have := (z 1).isLt;have := (z 2).isLt;have := (z 3).isLt
  unfold stamp projVec at e
  funext i
  apply Fin.ext
  fin_cases i <;> first | change (t 0).val=(z 0).val; omega | change (t 1).val=(z 1).val;omega | change (t 2).val=(z 2).val;omega | change (t 3).val=(z 3).val;omega

variable (b : ℕ)
abbrev SourcePoint := Fin (radix b) × Masks.Mask

def project (p : SourcePoint b) : Projected := fun i =>
  ⟨testRank b p.1 p.2 i,by
    have z := testBound b p.1 p.2 i
    have t : cap b ≤ 8 := by unfold cap;split_ifs <;> decide
    omega⟩
theorem markProject (p : SourcePoint b) :
    markSlot b (projVec (project b p)) = p.2 := by
  funext i
  simp only [markSlot,projVec,project,testRank]
  by_cases e : p.2 i=true <;> simp [e]
  exact Paths.bounded b p.1 (4*b+i.val)

def massCode := pack 65536 (fun _ : SourcePoint b => 1) (fun p => stamp (projVec (project b p)))
def projectMass (t : Quad) := _root_.Alias29.PairedMatrix.field 65536 (massCode b) (stamp t)
theorem projectionPrice (t : Projected) :
    projectMass b (projVec t) = (univ.filter fun p => project b p=t).card := by
  rw [projectMass,field_eq,massCode,recover _ _ _ 10000 (fun p => stampBound _) _ _ (stampBound _)]
  · simp [atDegree,stampInj]
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one,SourcePoint,Fintype.card_prod,Fintype.card_fin]
  have z : Fintype.card Masks.Mask=16 := by simp [Masks.Mask]
  rw [z,Nat.cast_id]
  have := (limits b).2
  omega
theorem projectSum (F : Quad → Masks.Mask → ℤ) :
    (∑ y : Fin (radix b), ∑ x : Masks.Mask, F (testRank b y x) x) =
    _root_.Alias29.Transform.cube 9 4 (fun t => (projectMass b t:ℤ)*F t (markSlot b t)) := by
  symm
  let G := fun t : Projected => F (projVec t) (markSlot b (projVec t))
  rw [_root_.Alias29.Transform.grid]
  change (∑ t : Projected, (projectMass b (projVec t):ℤ) * G t) = _
  simp only [projectionPrice,←nsmul_eq_mul,←sum_const]
  rw [sum_fiberwise',Fintype.sum_prod_type]
  simp only [G,markProject]
  rfl
#print axioms projectSum
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
