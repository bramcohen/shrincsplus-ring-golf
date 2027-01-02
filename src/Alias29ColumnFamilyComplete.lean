import Alias29ColumnFamilyRun
import Alias29ColumnFamilyProduce
namespace Alias29.Shortage.Keys.Family.Fts
open ShrincsGolf OracleComp OracleSpec Alias29.Images Alias29.Images.Ring Alias29.Images.FieldTree
open ShrincsGolfCandidate.S2795.Scheme ShrincsGolfCandidate.S2795.Machine.Base
open Short2755.Primary.RootGame.FitsCert
noncomputable section
set_option exponentiation.threshold 10000
open Alias29.Digest
attribute [local irreducible] Plan.rounds Alias29.Digest.layout
set_option maxHeartbeats 100000
set_option maxRecDepth 680
section
section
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

def extract (pos depth : Nat) (u : Nat → Node) : Leaves :=
  (Sr.ftsCtx pos ((List.range (2^depth)).map fun i => (u (2*i),u (2*i+1)))).lv
def raw (key : BitVec 128) (x : Accepted) (h : Hash) : Leaves :=
  extract (Pre.position x) (height x) ((evalWithAnswerFn h (Ring.program key x)) 0).data
attribute [local irreducible] extract
theorem value {x y : Accepted} {key : BitVec 128} {h g : Hash}
    (same : Fields.coord x = Fields.coord y)
    (hs : SameAt h g (header (BitVec.ofNat 64 (Pre.position x)))) :
    raw key x h = raw key y g := by
  have eq : Pre.position x = Pre.position y := by simp only [Pre.position,same]
  have ht : height x = height y := by simp only [height,same]
  have b : (logical key x).hdr = (logical key y).hdr := by
    change header (BitVec.ofNat 64 (Pre.position x)) = header (BitVec.ofNat 64 (Pre.position y))
    rw [eq]
  have r := rounds (p:=logical key x) (q:=logical key y) hs b rfl ht 45 le_rfl (fun _ => 0)
  have v := congr (congr (congrArg extract eq) ht) r
  exact v

#print axioms value
end

variable {D : Finset Query}
def tips (key : BitVec 128) (a : P) (x : D → Ans) : Leaves :=
  raw key (rep a) (Final.table x)
theorem exactTips (key : BitVec 128) (a : Accepted) (x : D → Ans) :
    tips key (Fields.coord a) x = raw key a (Final.table x) :=
  value (coord _) (fun _ _ _ => rfl)
def data (D : Finset Query) : Data D :=
  sources tips fun _ _ _ _ u => value rfl (tableAgrees u _)
def layers (cap : OpenSpace D) := make cap (data D)
#print axioms layers
#print axioms exactTips
end
end Alias29.Shortage.Keys.Family.Fts
