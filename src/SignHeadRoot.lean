import SignHeadStart

/-! Connect a successful physical root scan to the first owner
seek, including setup, skipped salts and the admitted lower calls. -/
namespace Alias29.U2752.Signer.Scan.VisitData.SavedScan
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Contest Alias29.SignRetry
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.Digest (Place)
open Uniform2752.Visit.HT3 (OpenScan)
open Alias29.U2752.Top (Top2752)
open HT3.Opening (Roots projected)
open PaidSign (Piece)
open Attached (Layer)
open Attached.Route.HeadTrail (Blank)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000
attribute [local irreducible] SaltWire.index SaltWire.hide RingRows.price

variable {tree old : MachineState} {h : Hash} {S : OpenScan} {t : Top2752 S.toScan}
  {p : Place} {r : Nat} {seek : Layer → Nat}
  {input : ShrincsGolf.Input images2752.sizes .sign}

open Alias29.U2752.HT3.Root (Accepted Ready Readable Workspace accept aligned successCost)

/-- The original root pointers and the input workspace are read
before the scan. Only the accepted tree has to supply searches. -/
theorem from_root_funded {s : MachineState} {i j rows cols : Nat}
    (roots : Roots (Alias29.U2752.HT3.Root.chosen s i j) (S.chosen t.out))
    (ready : Alias29.U2752.HT3.Root.Ready s 0x5808 0x1010 rows cols)
    (pair : TopCombine.First (TopBatch.prepared s) rows cols i j)
    (space : Workspace (initialState images2752 .sign input) s)
    (blank : Blank s) (limit : r < 2^25)
    (skip : ∀ i, i < r → Digest.select (TopTokens.mark (S.pair t.out)) []
      (h (SaltWire.index (initialState images2752 .sign input) h i)) = none)
    (hit : Digest.select (TopTokens.mark (S.pair t.out)) []
      (h (SaltWire.index (initialState images2752 .sign input) h r)) = some p)
    (rest : ∀ tree, Accepted s tree 0x1010 rows cols i j → Roots tree (S.chosen t.out) →
      Remaining (initialState images2752 .sign input) tree S t h (2^25 - (r+1)) 25 [] p seek) :
    let z := initialState images2752 .sign input
    let bound := r+2 + price p seek
    ∃ tree, Accepted s tree 0x1010 rows cols i j ∧ Roots tree (S.chosen t.out) ∧
      Steps image s (successCost cols i j + 1) (successCost cols i j + 1) (tree.setPC 0x1018) ∧
      Piece image h (Endpoint h s bound
        (FundedReceipt z tree S t h (2^25 - (r+1)) 25 [] p seek)) s bound := by
  intro z bound
  have safe : Readable s i j := roots.selected.valid
  obtain ⟨tree,run,out⟩ := accept TopBatch.signer_batch TopCall.signer ready pair (aligned safe)
  have next := Entry.selected (t := tree) out.pc (by rw [out.flag]; decide)
  have prefixRun := run.trans next
  have d := out.chosen safe space
  have data := roots.accepted out
  have empty : Blank tree := blank.transfer fun x _ _ => by
    rw [MachineState.getMem,out.mem]; rfl
  obtain ⟨o,path⟩ := first_funded data d.state d.frame empty limit skip hit (rest tree out data)
  refine ⟨tree,out,data,prefixRun,reached ?_⟩
  refine Piece.bind (b := bound) (c := 0) ⟨_,.steps prefixRun path⟩ ?_
  exact fun _ done => ⟨0,.next done.1⟩

theorem from_root {s : MachineState} {i j rows cols : Nat}
    (roots : Roots (Alias29.U2752.HT3.Root.chosen s i j) (S.chosen t.out))
    (ready : Alias29.U2752.HT3.Root.Ready s 0x5808 0x1010 rows cols)
    (pair : TopCombine.First (TopBatch.prepared s) rows cols i j)
    (space : Workspace (initialState images2752 .sign input) s)
    (blank : Blank s) (limit : r < 2^25)
    (skip : ∀ i, i < r → Digest.select (TopTokens.mark (S.pair t.out)) []
      (h (SaltWire.index (initialState images2752 .sign input) h i)) = none)
    (hit : Digest.select (TopTokens.mark (S.pair t.out)) []
      (h (SaltWire.index (initialState images2752 .sign input) h r)) = some p)
    (rest : ∀ tree, Accepted s tree 0x1010 rows cols i j → Roots tree (S.chosen t.out) →
      Remaining (initialState images2752 .sign input) tree S t h (2^25 - (r+1)) 25 [] p seek) :
    let z := initialState images2752 .sign input
    let bound := r+2 + price p seek
    ∃ tree, Accepted s tree 0x1010 rows cols i j ∧ Roots tree (S.chosen t.out) ∧
      Steps image s (successCost cols i j + 1) (successCost cols i j + 1) (tree.setPC 0x1018) ∧
      Piece image h (Endpoint h s bound
        (Receipt z tree S t h (2^25 - (r+1)) 25 [] p seek)) s bound := by
  intro z bound
  obtain ⟨tree,out,data,run,path⟩ :=
    from_root_funded roots ready pair space blank limit skip hit rest
  exact ⟨tree,out,data,run,forget_credit path⟩

#print axioms from_root_funded
#print axioms from_root
end Alias29.U2752.Signer.Scan.VisitData.SavedScan
