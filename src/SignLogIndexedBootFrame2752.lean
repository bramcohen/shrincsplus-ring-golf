import SignLogCapSeed2752
import SignLogIndexedBootRecord2752
import SignLogIndexedBootCounts2752
import SignLogIndexedBootSeed2752
import SignLogCapBootSpan2752

/-! See docs/reduction/SignLogIndexedBootProof2752.md. -/
namespace Alias29.U2752.LogCap.BootProof
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Alias29.Contest.SaltWire (seed)
open Alias29.Images.FieldTree (Node)
open Signer.Scan
open Signer.TopTokens (Stored mark)
open SignerLog (image sub)
open SignerLog.Log (LOG)
open SignerLog.Scan.CapBootRange (either)
open SignerLog.Scan.TargetStages.CapSeed (seed_span)
open SignerLog.Scan.TargetStages.Issue (Prefix TracePrefix)
open ShrincsGolfCandidate.M167_2832.Machine.Rv
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

variable {s tree z : MachineState} {p : Node × Node}

theorem from_counts {prev : MachineState} (built : Signer.Counts.Done prev s)
    (d : Counted z (mark p) s) (initial : BeforeSeed z z)
    (zero : s.getMem LOG = 0) (saved : SavedPath.Data tree s)
    (words : ∀ x : Word, x = 16 ∨ x = 24 → s.getMem x = z.getMem x)
    (tokens : Stored s p) (identity : chosenPair tree = p) (span : BootSpan z s) (h : Hash) :
    ∃ u, Prefix image h either s u 3619 ∧ TracePrefix h either s u 3619 [seed z] ∧
      BootFrame z tree h p u ∧ BootSpan z u := by
  obtain ⟨t,run,narrow⟩ := NarrowRun.run d.pc
  have pc := narrow.pc
  have state := narrow.regs .x2 (by decide)
  have keep := narrow.frame
  have base := state.trans d.state
  have pre : BeforeSeed z t := by
    apply (initial.keep d.frame).keep
    intro a w
    apply keep
    rcases w with w | hist | hi
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at w
      rcases w with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    · unfold Bitmap.Region at hist
      omega
    · omega
  let u := Seed.done t (h (seed z))
  have ready : Seed.Ready z h t u := Seed.ready base pre.same h
  obtain ⟨ix,paid⟩ := ready.counters pre.index pre.paid
  have log : u.getMem LOG = 0 :=
    (ready.high LOG (by decide)).trans ((keep LOG (by decide)).trans zero)
  have data : SavedPath.Data tree u := by
    apply saved.transfer
    intro a ha
    unfold SavedPath.region at ha
    exact (ready.high a (by omega)).trans (keep a (by omega))
  have high : ∀ x : Word, 0xff6000 ≤ x.toNat → u.getMem x = z.getMem x := by
    intro x hx
    exact (ready.high x (by omega)).trans
      ((keep x (.inr (by omega))).trans (d.frame x (.inr (.inr hx))))
  have low : ∀ x : Word, x = 16 ∨ x = 24 → u.getMem x = z.getMem x := by
    intro x hx
    have small : x.toNat < 32 := by rcases hx with rfl|rfl <;> decide
    have ne : x ≠ 0x18e0 ∧ x ≠ 0x18e8 := by rcases hx with rfl|rfl <;> decide
    exact (ready.frame x (.inl (by omega)) ne.1 ne.2).trans
      ((keep x (.inl (by omega))).trans (words x hx))
  have record : Stored u p := by
    apply keep_tokens tokens
    intro q lo hi
    exact (ready.frame q (by omega) (by rintro rfl; exact absurd hi (by decide))
      (by rintro rfl; exact absurd hi (by decide))).trans (keep q (by omega))
  have here : SignerLog.Scan.CapBootRange.Inside s :=
    SignerLog.Scan.CapBootRange.start (by rw [d.pc]; decide)
  obtain ⟨pathRun,trace⟩ := (SignerLog.Scan.CapBootRange.ordinary here run).sound h
  obtain ⟨last,calls⟩ := seed_span pc base pre h
  refine ⟨u,pathRun.trans last,trace.trans calls,
    ⟨ready.pc,ready.state,ix,paid,log,ready.bitmap pre.bitmap,ready.saved pre.limits,
      ready.table pre.table,record,identity,data,high,low,
      allCounts.from_rows built narrow (fun x hx => ready.high x (by omega))⟩,?_⟩
  intro x lo hi
  exact (ready.high x (by omega)).trans ((keep x (by omega)).trans (span x lo hi))

theorem from_choice {input : ShrincsGolf.Input sub.sizes .sign} (h : Hash)
    (d : Chosen (initialState sub .sign input) (mark p) tree)
    (pair : chosenPair tree = p)
    (zero : tree.getMem LOG = 0)
    (words : ∀ x : Word, x = 16 ∨ x = 24 → tree.getMem x = (initialState sub .sign input).getMem x)
    (span : BootSpan (initialState sub .sign input) tree) :
    ∃ u j, j ≤ 51860 ∧ Prefix image h either (tree.setPC 0x1018) u (j+3619) ∧
      TracePrefix h either (tree.setPC 0x1018) u (j+3619) [seed (initialState sub .sign input)] ∧
      BootFrame (initialState sub .sign input) tree h p u ∧ BootSpan (initialState sub .sign input) u := by
  have same : initialState sub .sign input = initialState legacy2752 .sign input :=
    SignerLog.Scan.legacy_initial input
  rw [same] at d words span ⊢
  obtain ⟨s,j,c,cap,_,run,⟨_,built⟩,saved,counts,tokens,frame⟩ := selected_counts (input := input) d
  rw [pair] at tokens
  have data : SavedPath.Data tree s :=
    ⟨saved,(PathData.loaded input).transfer fun x lo _ =>
      counts.frame x (.inr (.inr (by omega)))⟩
  obtain ⟨u,pathRun,trace,out,kept⟩ := from_counts built counts (BeforeSeed.initial input)
    ((frame LOG (by decide)).trans zero) data
    (fun x hx => (frame x (.inl (by rcases hx with rfl|rfl <;> decide))).trans (words x hx))
    tokens pair (fun x lo hi => (frame x (.inr (by omega))).trans (span x lo hi)) h
  have here : SignerLog.Scan.CapBootRange.Inside (tree.setPC 0x1018) :=
    SignerLog.Scan.CapBootRange.start (by change SignerLog.Scan.CapBootRange.body 0x1018 = true; decide)
  obtain ⟨first,quiet⟩ := (SignerLog.Scan.CapBootRange.ordinary here run).sound h
  exact ⟨u,j,cap,first.trans pathRun,quiet.trans trace,out,kept⟩

#print axioms from_counts
#print axioms from_choice
end Alias29.U2752.LogCap.BootProof
