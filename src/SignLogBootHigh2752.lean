import SignLogHigh2752
import SignLogBootSeed2752

/-! See docs/reduction/SignLogHigh2752.md. -/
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

theorem counted_plus (d : Counted z mark s) (initial : BeforeSeed z z)
    (zero : s.getMem LOG = 0) (saved : SavedPath.Data tree s)
    (words : SeedWords z s) (h : Hash) :
    ∃ v, ExitLink im h s v 3647 ∧
      Live' z h mark (scanMemoryPlus z h tree) (2^25) 26 initialTape v := by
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
  obtain ⟨last,live⟩ := first_link front log data
  have high : Stores.Menu.High z (firstScan u) := by
    intro x hx
    exact (resumed_mem u 0 x (.inr (by omega))).trans ((ready.high x (by omega)).trans
      ((keep x (.inr (by omega))).trans (d.frame x (.inr (.inr hx)))))
  have low : SeedWords z (firstScan u) := by
    intro x hx
    have small : x.toNat < 32 := by rcases hx with rfl|rfl <;> decide
    have ne : x ≠ 0x18e0 ∧ x ≠ 0x18e8 := by rcases hx with rfl|rfl <;> decide
    exact (resumed_mem u 0 x (.inl (by omega))).trans
      ((ready.frame x (.inl (by omega)) ne.1 ne.2).trans
        ((keep x (.inl (by omega))).trans (words x hx)))
  exact ⟨_,((ExitLink.steps run).trans (seed_link pc base pre h)).trans last,add_high live high low⟩

end
end Alias29.U2752.SignerLog.Scan.TargetStages
