import SignLoadedVisits
import HT3LaunchDown2752

/-! Bind the paid signer comparison to the actual loaded execution
at frame 514. The outstanding traversal sees the whole prefix from
the entry PC, including the same mark witnesses as the reveal. -/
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

/-- Every remaining-HT3 obligation starts at a reachable seek, with
the precise initial state and a bounded prefix under the same HASH. -/
theorem cost_from_next_tip {Out : Type} {T : Tariff}
    {visit : SaltWire.Salt → BitVec 256 → Place → OracleComp HashSpec (Stage ⊕ Out)}
    {blocks : Nat}
    (sk : SecretKey) (m : Message) (h : Hash) (fee : T.skip = 1)
    (rest : let z := initialState legacy2752 .sign (sk,m)
            ∀ u v i j,
              LeafMark.Runs .sign h z v i j 380726 → i ≤ 31226696 → j ≤ 89048402 →
              HT3.Launch.First sk h u → HT3.Launch.NextTip .sign h u v →
              Retained.Range h z v 0 389340 i →
              Piece image h (fun t => t.pc = 0x1010 ∧ (t.getReg .x10 ≠ 0 → Chosen z mark t))
                v blocks)
    (fits : 380727 + blocks ≤ T.setup)
    (work : let z := initialState legacy2752 .sign (sk,m)
            SearchTasks cut z h mark (bridge2 T mark visit m z (SaltWire.hide z h))) :
    let z := initialState legacy2752 .sign (sk,m)
    (evalWithAnswerFn h (legacy2752.run .sign (sk,m))).compressions ≤
      PaidSign.count z h (2^25) 26 (bridge2 T mark visit m z (SaltWire.hide z h)) := by
  apply PaidOnly.cost sk m h fee (records_withMemory _ _ _) _
    (paid (input := (sk,m)) work.remaining)
  intro z p
  let post := Live z h mark (inv z h mark) (2^25) 26 p.start
  let ret := fun t : MachineState => t.pc = 0x1010 ∧ (t.getReg .x10 ≠ 0 → Chosen z mark t)
  have tree : Piece image h ret z (380726 + blocks) := by
    obtain ⟨u,v,i,j,run,hi,hj,first,tip,marks⟩ := HT3.Launch.signer_next_tip sk m h
    have head : Piece image h (fun x => x = v) z 380726 :=
      ⟨_,HT3.Launch.segment (P := fun x => x = v) run rfl⟩
    apply head.bind
    rintro x rfl
    exact rest u _ i j run hi hj first tip marks
  have finish : ∀ t, ret t → Piece image h post t 1 := by
    rintro t ⟨pc,choice⟩
    by_cases bad : t.getReg .x10 = 0
    · have done := (Entry.reject (h := h) pc bad).bind (b' := 1) (o' := 0)
        (final := post) (fun _ no => no.elim)
      exact ⟨_,done⟩
    · have selected := choice bad
      obtain ⟨u,j,c,_,_,run,⟨_,counts⟩,saved,ok⟩ := selected.run_counts
      refine ⟨_,.steps (Entry.selected pc bad)
        (.steps run (ok.first_of_rows (BeforeSeed.initial (sk,m)) h ?_))⟩
      intro t v row frame live
      exact live.add_memory (of_rows selected ok counts saved row frame)
  obtain ⟨_,path⟩ := tree.bind finish
  exact ⟨_,path.weaken (by omega) le_rfl⟩

#print axioms cost_from_next_tip
end Alias29.U2752.Signer.Scan.VisitData
