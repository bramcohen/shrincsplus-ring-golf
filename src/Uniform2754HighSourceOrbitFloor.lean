import Uniform2754HighSourceOrbitExposure
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 14000

variable (k : Fin 3) (y : Ticket) (i : ℕ)
theorem rootBound (d : ℕ) :
    ((Event.path k y).site d).val < Event.width k*2^d := by
  induction d with
  | zero => rw [pow_zero,mul_one];exact (Event.owner k y).isLt
  | succ d ih =>
    rw [Path.follows,pow_succ,←mul_assoc]
    exact lt_of_le_of_lt (Nat.mod_le _ _) (by cases (Event.path k y).dir d <;> simp <;> omega)

theorem siblingBound :
    (firstFrame k y i).site.val < Event.width k*2^(i+1) := by
  have h := rootBound k y i
  rw [pow_succ,←mul_assoc]
  unfold firstFrame Sibling
  exact lt_of_le_of_lt (Nat.mod_le _ _) (by cases (Event.path k y).dir i <;> simp <;> omega)

theorem emptyZero (small : Event.width k*2^(i+1)≤1024)
    (x : Ticket) (v : ℤ) (lo : 1024≤v) (hi : v≤1025) :
    ¬marker (firstFrame k y i) k (i+1) 0 v x := by
  have l := (siblingBound k y i).trans_le small
  have r := (rootBound k x (i+1)).trans_le small
  intro h
  unfold marker FrameOf.atSite Geometry.same orient at h
  cases c : (firstFrame k y i).reverse <;> simp [c,size] at h <;> omega

theorem emptyOne (small : Event.width k*2^(i+2)≤1024)
    (x : Ticket) : ¬marker (firstFrame k y i) k (i+1) 1 1025 x := by
  have r := (rootBound k x (i+2)).trans_le small
  have l := siblingBound k y i
  rw [pow_succ _ (i+1),←mul_assoc] at small
  intro h
  unfold marker FrameOf.atSite Geometry.same orient at h
  rw [show i+1+1=i+2 by omega] at h
  have z (v : ℤ) (l : -1023 ≤ v) (m : v ≤ 1023) : v%2049 ≠ (1025:ℤ)%2049 := by omega
  apply z _ _ _ h <;> cases c : (firstFrame k y i).reverse <;> simp [size] <;> omega

def floor (k : Fin 3) (i : ℕ) := 11-(4+k.val)-(i+1)
theorem cutoff (h : floor k i ≠ 0) : Event.width k*2^(i+1)≤1024 := by
  unfold floor at h
  have m : i ≤ 5 := by omega
  fin_cases k <;> interval_cases i <;> first | decide | simp at h

theorem nextCutoff (h : 1 < floor k i) : Event.width k*2^(i+2)≤1024 :=
  cutoff k (i+1) (by unfold floor at *;omega)
#print axioms emptyZero
#print axioms emptyOne
#print axioms cutoff
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
