import SignLogOwnerInitial2752
import SignLogBootSelected2752
import SignLogBootSeed2752

/-! Carry the path buffer on the startup run up to the initial resume. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Contest Alias29.Contest.SaltWire Alias29.Contest.SaltWire.Machine
open Alias29.Contest.SaltWire.Machine.Example (seedCode)
open Alias29.U2752.Signer.Scan
open Alias29.U2752.SignerLog.History (im)
open Alias29.U2752.SignerLog.Log (LOG)
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.Digest (Mark)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000
attribute [local irreducible] seed SaltWire.index

variable {s z : MachineState} {h : Hash} {mark : Mark} {tree : MachineState}

theorem counted_slots (before : PathWire.Span z s) (d : Counted z mark s) (initial : BeforeSeed z z)
    (zero : s.getMem LOG = 0) (saved : SavedPath.Data tree s) (h : Hash) :
    ∃ u, ExitLink im h s u 3619 ∧ FirstResume z h mark u ∧
      u.getMem LOG = 0 ∧ SavedPath.Data tree u ∧ PathWire.Span z (firstScan u) ∧
      ∀ x : Word, 0x58000 ≤ x.toNat → (firstScan u).getMem x = s.getMem x := by
  obtain ⟨t,run,pc,state,keep⟩ := BootNarrow.run d.pc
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
  have front : FirstResume z h mark u := by
    refine ⟨ready.pc,ready.state,ix,paid,ready.saved pre.limits,ready.bitmap pre.bitmap,
      ready.table pre.table,ready.tokens ?_⟩
    intro x
    rw [keep _ (by split <;> decide)]
    exact d.tokens x
  have log : u.getMem LOG = 0 :=
    (ready.high LOG (by decide)).trans ((keep LOG (by decide)).trans zero)
  have data : SavedPath.Data tree u := by
    apply saved.transfer
    intro a ha
    unfold SavedPath.region at ha
    exact (ready.high a (by omega)).trans (keep a (by omega))
  refine ⟨u,(ExitLink.steps run).trans (seed_link pc base pre h),front,log,data,
    first_span before keep ready,?_⟩
  intro x hx
  exact (resumed_mem u 0 x (by omega)).trans
    ((ready.high x (by omega)).trans (keep x (by omega)))

theorem selected_slots {input : ShrincsGolf.Input images2752.sizes .sign}
    (choice : Chosen (initialState images2752 .sign input) mark tree)
    (span : PathWire.Span (initialState images2752 .sign input) tree)
    (zero : tree.getMem LOG = 0) (h : Hash) :
    let entry := initialState images2752 .sign input
    ∃ u, ExitLink im h (tree.setPC 0x1018) u 55479 ∧ FirstResume entry h mark u ∧
      u.getMem LOG = 0 ∧ SavedPath.Data tree u ∧ PathWire.Span entry (firstScan u) ∧
      ∀ x : Word, 0x58000 ≤ x.toNat → (firstScan u).getMem x = tree.getMem x := by
  intro entry
  obtain ⟨s,j,c,lim,_,run,_,saved,d,keep⟩ := selected_counts choice
  have before : PathWire.Span entry s := span.trans fun x lo _ => keep x (by omega)
  have data : SavedPath.Data tree s :=
    ⟨saved,(PathData.loaded input).transfer fun x lo _ => d.frame x (.inr (.inr (by omega)))⟩
  obtain ⟨v,path,ready,log,stored,pads,high⟩ := counted_slots before d (BeforeSeed.initial input)
    ((keep LOG (by decide)).trans zero) data h
  have init : ExitLink im h (tree.setPC 0x1018) s j := ExitLink.steps run
  exact ⟨v,(init.trans path).weaken (by omega),ready,log,stored,pads,
    fun x hx => (high x hx).trans (keep x hx)⟩

#print axioms counted_slots
#print axioms selected_slots
end
end Alias29.U2752.SignerLog.Scan.TargetStages
