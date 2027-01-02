import Uniform2752InteriorJointVectorSites

/-! JointVectorSites2752. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History.Sites
open Finset Contacts Paths Batch Law
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 20000
variable {q : ℕ} (k : Fin 3)
open Uniform2752InteriorBandCore.Exact (rankAtom)

def moveLabel {U V : Finset (Fin q)} (h : V = U) : ↥U ≃ ↥V where
  toFun x := ⟨x.val,h.symm ▸ x.property⟩
  invFun x := ⟨x.val,h ▸ x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable (a : Bucket q) (r : Ticket) (v : Fin q → Vector11) (w : Vector11)
local notation "A" => (fun i => rerank k (a i) (v i))
local notation "R" => rerank k r w
variable (b : Fin 11)
local notation "T" => 4*b.val
local notation "B" => BlockNames k a r T
local notation "lab" => blockLabel k a r T

def rankNames : B ≃ BlockNames k A R T :=
  Equiv.sumCongr (moveLabel (rankCenters k a r v w T (by omega)))
    (Equiv.sigmaCongrRight (fun i : Fin 4 =>
      moveLabel (rankArrive k a r v w (T+i.val) (by omega))))

theorem rankLabel (x : B) :
    blockLabel k A R T (rankNames k a r v w b x) = lab x := by
  cases x <;> rfl

theorem rankBirth (x : B) :
    bornAt k A R T (rankNames k a r v w b x) = bornAt k a r T x := by
  cases x <;> rfl

theorem rankPadded (x : B) (z : Fin 16) :
    Padded k A R T (rankNames k a r v w b x) z ↔ Padded k a r T x z := by
  unfold Padded
  rw [rankLabel]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro hi
  have lt : T+i < 44 := by omega
  rw [rankCenters k a r v w _ lt.le,rankTurn k _ _ _ lt,rankTurn k r w _ lt]

theorem rankObserved (x : B) (z : Fin 16) :
    observed k A R b (rankNames k a r v w b x) z =
      rankAtom b.val (w b) (v (lab x) b) (bornAt k a r T x) z := by
  unfold observed
  rw [rankLabel,rankBirth,rankDigits,rankDigits]

#print axioms rankLabel
#print axioms rankBirth
#print axioms rankPadded
#print axioms rankObserved
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History.Sites
