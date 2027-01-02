import SignLogCapMomentSharedHistoryRows2752
import SignLogCapMomentKeyRead2752
import SignLogCapMomentPaidTimedPrefix2752
import SignLogFloorSpan2752
import SignLogCapMomentSharedPassData2752
import SignLogCapMomentTranscript2752

/-! Trace operations for the historical query invariant.
See docs/reduction/CanonicalHistoricalQueries2752.md. -/

namespace Alias29.U2752.LogCap.Price
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64 Alias29.Contest
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Wire (unpackWord)
open SignerLog (image sub)
open Signer.Scan (reply)
open SignerLog.Scan (Both)
open SignerLog.Scan.TargetStages (RecordedPermission common recorded_permission_common_memory startup)
open SignerLog.Scan.TargetStages.Retry.A5 (PassedHistory)
open Uniform2752.Asked (calls calls_map calls_query_bind)
open Uniform2752.Digest (Mark Place)
open Uniform2752.Loop (History)
open Uniform2754.Calls.Digest (Stage)
set_option autoImplicit false
set_option maxHeartbeats 2500000

def HistoricalQueries (fs : History Place) (qs : List Query) : Prop :=
  ∀ q ∈ qs, unpackWord q.2 0 = 3 ∨ common q ∨ RecordedPermission fs q

def HistoricalAt {D : Finset Query} (sk : SecretKey) (tree : Sample D → MachineState)
    (mark : Sample D → Mark) (i : ℕ) (x : Sample D) : Prop :=
  HistoricalQueries (fsAt sub sk tree mark i x) (readAt sub sk tree mark i x)

def PassedAt {D : Finset Query} (sk : SecretKey) (tree : Sample D → MachineState)
    (mark : Sample D → Mark) (i : ℕ) (x : Sample D) : Prop :=
  PassedHistory (hashOf x) (evalWithAnswerFn (hashOf x) (startup sk x.1))
    (fsAt sub sk tree mark i x)

def ScanStepCalls {D : Finset Query} (sk : SecretKey) (tree : Sample D → MachineState)
    (mark : Sample D → Mark) (i : ℕ) (x : Sample D) : Prop :=
  ∃ rest, readAt sub sk tree mark (i+1) x =
    readAt sub sk tree mark i x ++ (scanQuery sub sk i x :: rest) ∧
    ∀ q ∈ rest, unpackWord q.2 0 ≠ 3

def BeforeScanAt {D : Finset Query} (sk : SecretKey) (tree : Sample D → MachineState)
    (mark : Sample D → Mark) (i : ℕ) (x : Sample D) : Prop :=
  BeforeScanList (entryOf sub sk x) (hashOf x (SaltWire.seed (entryOf sub sk x))) i
    (readAt sub sk tree mark i x)

theorem BeforeScanAt.step {D : Finset Query} {sk : SecretKey} {tree : Sample D → MachineState}
    {mark : Sample D → Mark} {i : ℕ} {x : Sample D}
    (old : BeforeScanAt sk tree mark i x) (suffix : ScanStepCalls sk tree mark i x) :
    BeforeScanAt sk tree mark (i+1) x := by
  obtain ⟨rest,eq,clean⟩ := suffix
  unfold BeforeScanAt
  rw [eq,show scanQuery sub sk i x = SaltWire.stream (entryOf sub sk x)
    (hashOf x (SaltWire.seed (entryOf sub sk x))) (BitVec.ofNat 64 i) from rfl]
  exact beforeScanList_step old clean

theorem HistoricalQueries.append {fs : History Place} {qs rs : List Query}
    (left : HistoricalQueries fs qs) (right : HistoricalQueries fs rs) :
    HistoricalQueries fs (qs ++ rs) := by
  intro q hq
  exact (List.mem_append.mp hq).elim (left q) (right q)

theorem HistoricalQueries.cons_record {fs : History Place} {qs : List Query} (f : Place × Stage)
    (older : HistoricalQueries fs qs) : HistoricalQueries (f::fs) qs := by
  intro q hq
  rcases older q hq with message | generic | ⟨g,mem,row,visited,allowed⟩
  · exact .inl message
  · exact .inr (.inl generic)
  · exact .inr (.inr ⟨g,List.mem_cons_of_mem _ mem,row,visited,allowed⟩)

theorem HistoricalQueries.transfer {fs gs : History Place} {t : MachineState} {qs : List Query}
    (prior : Both fs t) (current : Both gs t) (known : HistoricalQueries fs qs) :
    HistoricalQueries gs qs := by
  intro q hq
  rcases known q hq with message | generic | paid
  · exact .inl message
  · exact .inr (.inl generic)
  · exact .inr (.inr (recorded_permission_common_memory prior current paid))

theorem HistoricalQueries.scan {D : Finset Query} {fs : History Place}
    (sk : SecretKey) (x : Sample D) (i : ℕ) : HistoricalQueries fs [scanQuery sub sk i x] := by
  intro q hq
  rw [List.mem_singleton] at hq
  subst q
  obtain ⟨sa,eq⟩ := index_mem_message (entryOf sub sk x) (hashOf x) i
  apply Or.inl
  unfold scanQuery
  rw [← eq]
  exact BitVec.eq_of_toNat_eq (Uniform2752.GiveUp.LogRows.message_tag _ _)

theorem scan_raw_calls {entry tree s : MachineState} {h : Hash} {mark : Mark}
    {fs : History Place} {i j : ℕ} (scan : ScanAt entry tree h mark fs i j s) (n : ℕ) :
    calls h (execute image (13+n) s) = SaltWire.index entry h i ::
      calls h (execute image n (reply s (h (SaltWire.index entry h i)))) := by
  let scanCall := LogCap.call scan
  rw [show 13+n = n+1+12 by omega, scanCall.prep.execute (n+1), calls_map,
    execute_hash n scanCall.atHash.op scanCall.atHash.mode scanCall.atHash.valid,
    calls_query_bind, calls_map, scanCall.atHash.input] <;> rfl

theorem next_readAt_split {D : Finset Query} (sk : SecretKey) (tree : Sample D → MachineState)
    (mark : Sample D → Mark) (i : ℕ) (x : Sample D) {n : ℕ}
    (atNext : cutTime sub sk (readyOf sub sk tree mark) (i+1) x =
        cutTime sub sk (readyOf sub sk tree mark) i x + n)
    (live : runOpen sub sk x (cutTime sub sk (readyOf sub sk tree mark) i x)) :
    readAt sub sk tree mark (i+1) x = readAt sub sk tree mark i x ++
      calls (hashOf x) (execute image n (cutState sub sk tree mark i x)) := by
  unfold readAt cutState
  rw [atNext, Nat.add_comm _ n]
  exact SignFloor.ordered_split image (hashOf x) _ _ live n

#print axioms scan_raw_calls
#print axioms next_readAt_split

end Alias29.U2752.LogCap.Price
