import SignLogOwnerShape2752

/-! Build both shortage certificates on any common slot space.
See SignLogOwnerModel2752.md. -/
namespace Uniform2752.GiveUp.LogRows.Orders.OwnerModel
open Alias29.Shortage (Ans)
open Uniform2754.Shortage (profile)
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

variable {Q V : Type} [DecidableEq V] {s : Shape}

theorem leaf (n : ℕ) (pkt : Fin n ↪ Q) (dec : Ans → V)
    (low : ∀ a b, dec a = dec b → lowBits 119 a = lowBits 119 b) :
    Fits (TreeModel.singleTip n pkt dec low) (.leaf n) where
  slots := rfl
  old := rfl
  cap := rfl
  base e := Owner.empty _ _ (fun _ h => h)
  extra e := TreeModel.unchanged_extraShort_empty (TreeModel.singleTip n pkt dec low) e

theorem step {M : TreeModel Q V} (child : Fits M s)
    (same : s.old = s.cap) (done : s.extra = [])
    (pkt : V ↪ Q) (away : Disjoint M.region (Set.range pkt)) (dec : Ans → V)
    (low : ∀ a b, dec a = dec b → lowBits 119 a = lowBits 119 b) :
    Fits (TreeModel.unaryStep M pkt away dec low) (.step s) where
  slots := by
    change M.T + M.newCap = s.slots + s.cap
    rw [child.slots,child.cap]
  old := child.old
  cap := child.cap
  base e := child.base ((embAddLeft M.T M.newCap).trans e)
  extra e := by
    let A := TreeModel.unaryStep M pkt away dec low
    have bound : A.oldCap = s.cap := child.old.trans same
    rw [Shape.extra,done,Shape.cap,← bound]
    exact TreeModel.unchanged_extraShort_empty A e

theorem join {L R : TreeModel Q V} (left : Fits L s) (right : Fits R s)
    {b : ℕ} (hb : b ≤ 256) (agree : V → V → Bool)
    (o n : ℕ) (le : o ≤ n)
    (matchBits : ∀ a d : Ans,
      agree (L.outDec a) (R.outDec d) = decide (lowBits b a = lowBits b d))
    (apart : Disjoint L.region R.region) (pkt : V × V ↪ Q)
    (away : Disjoint (L.region ∪ R.region) (Set.range pkt))
    (dec : Ans → V) (low : ∀ a d, dec a = dec d → lowBits 119 a = lowBits 119 d) :
    Fits (TreeModel.joinNode agree o n le L R apart pkt away dec low) (.join b o n s) where
  slots := by
    change L.T + R.T + n = s.slots + s.slots + n
    rw [left.slots,right.slots]
  old := rfl
  cap := rfl
  base e := TreeModel.joinNode_oldShort_owner hb agree o n le L R
    (Nat.le_of_eq left.old.symm) (Nat.le_of_eq right.old.symm) matchBits apart pkt away dec low e (left.base _) (right.base _)
  extra e := by
    rw [Shape.extra,Shape.cap]
    split
    · rename_i same
      subst n
      exact TreeModel.unchanged_extraShort_empty
        (TreeModel.joinNode agree o o le L R apart pkt away dec low) e
    · exact TreeModel.joinNode_extraShort_owner hb agree o n le le_rfl L R
        (Nat.le_of_eq left.cap.symm) (Nat.le_of_eq right.cap.symm) matchBits apart pkt away dec low e (left.extra _) (right.extra _)

#print axioms leaf
#print axioms step
#print axioms join
end Uniform2752.GiveUp.LogRows.Orders.OwnerModel
