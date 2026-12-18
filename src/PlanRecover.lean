import TinyPlan
namespace Short2755.Primary.Trio.Track.Block
open ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootIndividual
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open _root_.Short2755.Primary.Trio.Joint (offset nextOffset)
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
attribute [local irreducible] edge lowPos lastBit

variable (x : Phys) (v : Path) (t : Fin 14)

def decode (b : Bool) : ℕ := if b then lastBit (liftPath x) else 1-lastBit (liftPath x)
theorem decodeBit : decode x (decide (lastBit v=lastBit (liftPath x)))=lastBit v := by
  have a := lastSmall v
  have b := lastSmall (liftPath x)
  simp only [decode,decide_eq_true_eq]
  split <;> omega

def useBit (a : Tip) : Option (Fin 2) :=
  match a with
  | some (0,b) => some ⟨decode x b % 2,Nat.mod_lt _ (by decide)⟩
  | _ => none
def useAlias (a : Tip) : Option (ℕ × ℕ) :=
  match a with
  | some (1,b) => some (wanted x,decode x b)
  | some (2,b) => some (other x,decode x b)
  | _ => none

theorem decoded : useBit x (codeTip x v) = (script x v).endBit ∧
    useAlias x (codeTip x v) = (script x v).projection := by
  simp only [codeTip,script,echo]
  split_ifs <;> simp only [useBit,useAlias,decodeBit,Option.some.injEq,and_true,and_self]
  all_goals first | exact Fin.ext ((Nat.mod_eq_of_lt (lastSmall v)).trans
    (Prod.mk.inj (rawEnd v)).2.symm) | trivial

def readPlan (p : Plan) : Script :=
  ⟨false,fun n => if stage n=t.val then atD p (n.val-offset t) else .none,
    useBit x p.2,useAlias x p.2⟩

theorem planScript : readPlan x t (plan x v t) = cutScript t (script x v) := by
  have m (n : Fin 43) (h : stage n=t.val) :
      atD (plan x v t) (n.val-offset t) = (script x v).word n := by
    have a := (containsStage n (by omega)).2
    rw [h] at a
    have eq := Nat.add_sub_of_le a.1
    have w : n.val-offset t < sizeAt t := by
      apply (localRange _ _).mp
      rw [eq]
      exact ⟨a.1,a.2,n.isLt⟩
    rw [localPulse _ _ _ _ w,eq];rfl
  unfold readPlan cutScript
  congr 1
  · funext n
    split
    · exact m _ (by assumption)
    · rfl
  · by_cases z : t.val=13
    · simp only [plan,if_pos z]; exact (decoded _ _).1
    · simp only [plan,if_neg z]; rfl
  · by_cases z : t.val=13
    · simp only [plan,if_pos z]; exact (decoded _ _).2
    · simp only [plan,if_neg z]; rfl

#print axioms planScript
end
end Short2755.Primary.Trio.Track.Block
