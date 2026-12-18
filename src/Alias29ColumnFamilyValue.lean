import Alias29ColumnFamilyPoint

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
end Alias29.Shortage.Keys.Family.Fts
