import SignLogCapIssueFrame2752
import SignLogCapLowerRows2752

/-! ringF of SignLogInstalledGridOwnerTrace2752 (bramcohen/w2-installed-grid): at the
ring checkpoint of a paid scan the owner failure frame holds. This is the proof of
`lower_back` started from the ring's own Saved, with the stack base from its Pending. -/
namespace Alias29.U2752.LogCap
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.Contest
open Signer.Scan.Attached.Route (Ring)
open Uniform2752.Digest (Place Mark)
open Uniform2752.Loop (History)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

variable {entry tree old decoded R : MachineState} {h : Hash} {mark : Mark}
    {fs : History Place} {i j : ℕ} {p : Place}

theorem ring_frame (d : ScanAt entry tree h mark fs i j old)
    (ring : Ring extra old decoded p (2^25-(i+1)) (26-(j+1)) R) (tab : HasCounts R) :
    OwnerFrame entry tree h mark fs i j p R := by
  have a := ring.toSaved
  have live := d.live
  unfold Active at live
  refine ⟨a.base,?_,?_,?_,?_,?_⟩
  · have ix := a.index (by omega)
    rw [show 2^25 - (2^25-(i+1)) = i+1 by omega] at ix
    exact ix
  · have count := a.paid
    omega
  · have word := a.fields 4320 (.inl (by decide))
    exact (congrArg BitVec.toNat word).trans (SignerLog.Scan.packed_pos a.coords)
  · apply d.both.frame
    rintro x (row|pair|log)
    · exact a.keep x (.inr (.inl row))
    · exact a.keep x (.inr (.inr pair))
    · exact a.extra x (.inr log)
  · apply d.carry.of_counts tab
    rintro x (retry|other)
    · exact a.keep x (.inl retry)
    · exact a.extra x (.inl other)

#print axioms ring_frame
end Alias29.U2752.LogCap
