import Uniform2752KeygenHandoff
import HT3LaunchStatic2752

/-! Statement and proofs; built by the lead before landing.

The first tip and two empty scans leave all fields of the seven header records used at the end of
keygen intact at every h-free keygen handoff, recovered from the installed frame table of the
shape field. -/
namespace Alias29.U2752.KeygenPath
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open HT3.Launch
open TopBatch (read w)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

theorem Handoff0.initial {sk : SecretKey} {t : MachineState} (r : Handoff0 sk t) :
    HT3.Before.Initial t 0x1020 ∧
      ∃ a v, HT3.Frames.Heap 823 a v ∧ ∀ z ∈ 0x920f4 :: HT3.Before.fixed, read t z = read v z := by
  obtain ⟨_,u,_,record,parent⟩ := r.shape
  have d := record.snapshot
  obtain ⟨a,v,heap,mem⟩ := d.init
  have all (z : Nat) (hz : z ∈ 0x920f4 :: HT3.Before.fixed) : read t z = read v z := by
    have space : ∀ i ∈ 0x920f4 :: HT3.Before.fixed,
        0x92040 ≤ (alignToDword (w i)).toNat ∧ (alignToDword (w i)).toNat < 0x92200 := by
      decide +kernel
    obtain ⟨lo,hi⟩ := space z hz
    have one : alignToDword (w z) ≠ HT3.Frames.addr 512 := by
      rintro eq
      rw [eq] at hi
      exact absurd hi (by decide)
    have two : alignToDword (w z) ≠ HT3.Frames.addr 256 + 24 := by
      rintro eq
      rw [eq] at hi
      exact absurd hi (by decide)
    unfold TopBatch.read MachineState.getWord32
    rw [parent.keep _ one two,mem _ lo (by omega)]
  obtain ⟨head,empty⟩ := HT3.Before.headers heap
  have ctl : HT3.Before.Control u 0x1020 := ⟨d.root,⟨d.control,
    (parent.keep 0xb2000 (by decide) (by decide)).symm.trans r.link⟩,d.ports⟩
  exact ⟨⟨ctl.move parent.retained (parent.keep _ (by decide) (by decide)),
    head.move (fun z hz => all z (List.mem_cons_of_mem _ hz)),
    (all _ List.mem_cons_self).trans empty⟩,a,v,heap,all⟩

#print axioms Handoff0.initial
end Alias29.U2752.KeygenPath
