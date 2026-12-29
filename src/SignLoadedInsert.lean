import SignLoadedVisits
import HT3LaunchInsert2752

/-! Compare the loaded signer to its paid run after the first HT3 insertion.
The two HASH calls for the second tip and its parent use the same oracle. -/
namespace Alias29.U2752.Signer.Scan.VisitData
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Contest Alias29.SignRetry
open PaidSign (Piece)
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.Digest (Mark Place)
open Uniform2754.Calls.Digest (Stage)
open Attached (Layer)
open Attached.Route (Request Ring Retry)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1700000

variable {mark : Mark} {cut : OwnerCut}

/-- Start the outstanding HT3 run in mode zero with the first parent saved.
The setup allowance includes the seed in addition to the 380726 HT3 blocks. -/
theorem cost_from_insert {Out : Type} {T : Tariff}
    {visit : SaltWire.Salt → BitVec 256 → Place → OracleComp HashSpec (Stage ⊕ Out)}
    {blocks : Nat}
    (sk : SecretKey) (m : Message) (h : Hash) (fee : T.skip = 1)
    (rest : let z := initialState legacy2752 .sign (sk,m)
            ∀ s u v i j, Entry.Invocation sk m z s →
              LeafMark.Runs .sign h s v i j 380726 → i ≤ 31226635 → j ≤ 89048341 →
              HT3.Launch.First sk h u → HT3.Launch.FirstInsertion .sign h u v →
              Retained.Range h s v 0 389340 i →
              Piece image h (fun t => t.pc = 0x1010 ∧ (t.getReg .x10 ≠ 0 → Chosen z mark t))
                v blocks)
    (fits : 380727 + blocks ≤ T.setup)
    (work : let z := initialState legacy2752 .sign (sk,m)
            SearchTasks cut z h mark (bridge2 T mark visit m z (SaltWire.hide z h))) :
    let z := initialState legacy2752 .sign (sk,m)
    (evalWithAnswerFn h (legacy2752.run .sign (sk,m))).compressions ≤
      PaidSign.count z h (2^25) 26 (bridge2 T mark visit m z (SaltWire.hide z h)) := by
  apply cost_from_seek (blocks:=2 + blocks) sk m h fee _ (by omega) work
  intro z s u i j call front hi hj first marks
  obtain ⟨v,k,path,hk,data⟩ := HT3.Launch.Loaded.first_insert first
  have head : Piece image h (fun x => x = v) u 2 :=
    ⟨_,HT3.Launch.segment (P := fun x => x = v) path rfl⟩
  apply head.bind
  rintro x rfl
  exact rest s u _ _ _ call (LeafAll.join front path) (by omega) (by omega) first data
    (marks.trans (Retained.skip ⟨_,2,path⟩ marks.bound data.marks))

#print axioms cost_from_insert
end Alias29.U2752.Signer.Scan.VisitData
