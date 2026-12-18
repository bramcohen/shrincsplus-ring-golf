import Alias29ColumnFamilyRun

namespace Alias29.Shortage.Keys.Family.Fts
open ShrincsGolf OracleComp OracleSpec Alias29.Images Alias29.Images.Ring Alias29.Images.FieldTree
open ShrincsGolfCandidate.S2795.Scheme ShrincsGolfCandidate.S2795.Machine.Base
open Short2755.Primary.RootGame.FitsCert
noncomputable section
set_option maxRecDepth 680
set_option maxHeartbeats 100000
set_option exponentiation.threshold 10000

open Alias29.Digest
attribute [local irreducible] Plan.rounds Alias29.Digest.layout
def point (a : P) : Physical := ⟨a,(0,⟨0,by unfold multiplicity;split_ifs <;> decide⟩),(0,0),0,0,0⟩
def rep (a : P) := layout.symm (point a)
theorem coord (a : P) : Fields.coord (rep a) = a := by
  exact congrArg Sigma.fst (layout.apply_symm_apply (point a))
attribute [local irreducible] rep
theorem height_pos (x : Accepted) :
    height x = l0.profile (Fields.coord x) ∧ Pre.position x = l0.pos (Fields.coord x) := by
  constructor
  · simp only [height,Fields.height,l0,cls,kind]
    split_ifs <;> rfl
  · simp only [Pre.position,l0,ftsID,branchID,tailID];omega

#print axioms height_pos
end
end Alias29.Shortage.Keys.Family.Fts
