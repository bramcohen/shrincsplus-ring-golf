import Uniform2754ChainScalarProofCone
namespace Uniform2754.ChainScalarProof
open Short2755.Primary.RootGame.Alias29.Reentry.Partial Finset
open _root_.Alias29
set_option maxHeartbeats 5000000
set_option maxRecDepth 22000
noncomputable section
open Short2755.Primary.RootGame.Alias29
open Contacts Paths Reentry Reentry.Paired
open scoped Classical

def silentSet (b : ℕ) (x y : Fin (radix b)) (r : Run) : Sub :=
  univ.filter fun i => ¬vec b x i < (r.atSlot i.val).bid (vec b x i) (vec b y i)

theorem jointCount (b : ℕ) (x : Fin (radix b)) (r : Run) (hr : r.valid) (m : M) :
    oneCount b (.plain r) (testRank b x m) =
      ∑ y : Fin (radix b), atomMass (silentSet b x y r) 1 m := by
  apply Nat.cast_injective (R:=ℚ)
  rw [countValue _ _ _ (testBound b x m),Nat.cast_sum]
  apply sum_congr rfl
  intro y _
  have e : cond (silentSet b x y r) m ↔ clear4 b r x y m := by
    simp [cond,silentSet,clear4]
  change Masks.ind (_ ≤ _) = _
  rw [atomMass,e,clearIff4 _ _ hr]
  simp [Masks.ind,Choice.run]
  congr 1 <;> apply Subsingleton.elim

theorem rawCone (b : ℕ) (x : Fin (radix b)) (r : Run) (hr : r.valid) :
    Cone (fun m => raw4 b (testRank b x m) r) := by
  unfold raw4
  simp_rw [jointCount _ _ _ hr]
  exact (Cone.const _).mul (Cone.sum _ (fun y => atomMass (silentSet b x y r) 1)
    (fun y _ => Cone.atom ..))

theorem bucketCone (b : ℕ) (x : Fin (radix b)) (l : List Run)
    (h : ∀ r ∈ l,r.valid) :
    Cone (fun m => bucket4 b (testRank b x m) l) := by
  induction l with
  | nil => exact Cone.const 0
  | cons r l ih =>
    simp only [List.forall_mem_cons] at h
    exact (rawCone _ _ _ h.1).add (ih h.2)

theorem sampleCone (b : ℕ) (x : Fin (radix b)) (k j u v : ℕ) :
    Cone (fun m => sample4 b (testRank b x m) k j u v) := by
  have A := bucketCone b x still4 (by simp [still4, Run.valid])
  have B := rawCone b x (.initial 4) le_rfl
  have X := bucketCone b x new4 (by simp [new4, Run.valid])
  have Y := bucketCone b x thru4 (by simp [thru4, Run.valid])
  exact (((B.pow u).mul (A.pow (k-u))).mul (Cone.const (k.choose u))).mul
    (((Y.pow v).mul (X.pow (j-v))).mul (Cone.const (j.choose v)))
#print axioms sampleCone
end
end Uniform2754.ChainScalarProof
