import SignLogCapMomentSharedBuilderCyl2752
import SignLogCapMomentPaidA5LowerTrace2752

/-! Fixed counting cutoff for a physical common builder transcript.
See docs/reduction/SharedBuilderQueryCut2752.md. -/

namespace Alias29.U2752.LogCap.Price
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64 Alias29.Contest
open SignerLog (image leafSteps)
open SignerLog.Scan.TargetStages (common)
open SignerLog.Scan.TargetStages.Retry.A5 (Paid Builder LowerPacketSplit)
open Signer.Scan.Attached (Layer)
open Uniform2752.Asked (calls)
open Finset
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 3500000

/-- Run at most the first `n` oracle queries, irrespective of ordinary execution fuel. -/
def takeQueries {α : Type} (n : ℕ) (prog : OracleComp HashSpec α) : OracleComp HashSpec Unit :=
  OracleComp.construct (fun _ _ => pure ()) (fun q _ next k =>
    match k with
    | 0 => pure ()
    | j+1 => HashSpec.query q >>= fun a => next a j) prog n

theorem takeQueries_calls {α : Type} (h : Hash) (n : ℕ) (prog : OracleComp HashSpec α) :
    calls h (takeQueries n prog) = (calls h prog).take n := by
  induction prog using OracleComp.inductionOn generalizing n with
  | pure a =>
    cases n <;> rfl
  | query_bind q next ih =>
    cases n with
    | zero => rfl
    | succ n =>
      change calls h (HashSpec.query q >>= fun a => takeQueries n (next a)) =
        (q :: calls h (next (h q))).take (n+1)
      rw [calls_query_bind,List.take_succ_cons,ih]

def builderQueryCut (l : Layer) (s : MachineState) : OracleComp HashSpec Unit :=
  takeQueries (LowerLeaf.All.blocks l) (execute image CYCLE_LIMIT s)

theorem builder_query_cut_calls {h : Hash} {l : Layer} {s t : MachineState} {pre : List Query}
    (build : Builder h l s t pre) : calls h (builderQueryCut l s) = pre := by
  obtain ⟨n,path,reads,within⟩ := build.path
  have cap : 4+n ≤ CYCLE_LIMIT := (Nat.add_le_add_left within 4).trans
    (show 4+leafSteps l ≤ CYCLE_LIMIT by cases l <;> decide +kernel)
  have raw := (TimedCalls.of_stopped_at_length path reads).2 (CYCLE_LIMIT - (4+n))
  rw [show CYCLE_LIMIT - (4+n) + (4+n) = CYCLE_LIMIT by omega] at raw
  unfold builderQueryCut
  rw [takeQueries_calls, raw, ← build.length, List.take_left]

theorem builder_query_cut_common {x : Paid} {h : Hash} {l : Layer} {s : MachineState} {qs : List Query}
    (split : LowerPacketSplit x l s h qs) : ∀ q ∈ calls h (builderQueryCut l s), common q := by
  obtain ⟨t,pre,search,_,build,generic,_⟩ := split
  rw [builder_query_cut_calls build]
  exact generic

theorem builder_return_on_query_agreement {h f : Hash} {l : Layer} {s t : MachineState} {pre : List Query}
    (build : Builder h l s t pre)
    (agree : ∀ q ∈ calls h (builderQueryCut l s), f q = h q) :
    ∃ k, k ≤ CYCLE_LIMIT ∧
      evalWithAnswerFn f (execute image k s) = evalWithAnswerFn h (execute image k s) ∧
      (evalWithAnswerFn f (execute image k s)).exit = .unfinished ∧
      (evalWithAnswerFn f (execute image k s)).state = t := by
  obtain ⟨n,path,reads,within⟩ := build.path
  have cap : 4+n ≤ CYCLE_LIMIT := (Nat.add_le_add_left within 4).trans
    (show 4+leafSteps l ≤ CYCLE_LIMIT by cases l <;> decide +kernel)
  obtain ⟨⟨opened,state⟩,raw⟩ := TimedCalls.of_stopped_at_length path reads
  have exactReads := raw 0
  rw [Nat.zero_add] at exactReads
  change _ = pre ++ [] at exactReads
  rw [List.append_nil] at exactReads
  have same := Uniform2752.Asked.eval_on_calls h f (execute image (4+n) s)
    (fun q hq => agree q (by rwa [builder_query_cut_calls build,← exactReads]))
  rw [← same] at opened state
  exact ⟨4+n,cap,same,opened,state⟩

theorem builder_return_on_cylinder {D : Finset Query} (m : Message) {z g : D → BitVec 256}
    {S : Finset D} {l : Layer} {s t : MachineState} {pre : List Query}
    (build : Builder (hashOf ((m,z) : Sample D)) l s t pre)
    (held : Cyl (S ∪ builderReadSet m (builderQueryCut l s) z) (fun q => z q.val) g) :
    ∃ k, k ≤ CYCLE_LIMIT ∧
      evalWithAnswerFn (hashOf ((m,g) : Sample D)) (execute image k s) =
        evalWithAnswerFn (hashOf ((m,z) : Sample D)) (execute image k s) ∧
      (evalWithAnswerFn (hashOf ((m,g) : Sample D)) (execute image k s)).exit = .unfinished ∧
      (evalWithAnswerFn (hashOf ((m,g) : Sample D)) (execute image k s)).state = t :=
  builder_return_on_query_agreement build (builder_agree_on_calls m (builderQueryCut l s) held)

#print axioms takeQueries_calls
#print axioms builder_query_cut_calls
#print axioms builder_return_on_cylinder

end
end Alias29.U2752.LogCap.Price
