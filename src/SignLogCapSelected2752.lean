import SignLogIndexedBootCounts2752
import SignLogCapSeed2752

/-! See docs/reduction/SignLogCapSelected2752.md. -/
namespace Alias29.U2752.LogCap
open SignerLog (image sub)
open SignerLog.Scan
open Alias29.U2752.Signer hiding image
open Alias29.U2752.Signer.Scan
open Alias29.U2752.SignerLog.Log (LOG)
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.Digest (Mark)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

variable {s tree v : MachineState} {mark : Mark} {sk : SecretKey} {m : Message}
    {h : Hash} {a b c : ℕ}

def PackedChoice (s : MachineState) : Prop :=
  PadZero s ∧ Top.quotient (chosenPair s).1 < 2^62 * 190214365 ∧
    Top.quotient (chosenPair s).2 < 2^62 * 190214365

theorem selected {input : ShrincsGolf.Input sub.sizes .sign} (h : Hash)
    (d : Chosen (initialState sub .sign input) mark tree)
    (pack : PackedChoice tree)
    (zero : tree.getMem LOG = 0)
    (words : ∀ x : Word, x = 16 ∨ x = 24 → tree.getMem x = (initialState sub .sign input).getMem x) :
    FixedSegment image h (LogCap.Ready (initialState sub .sign input) tree h mark 0 0)
      (tree.setPC 0x1018) 1 55529 := by
  have same := SignerLog.Scan.legacy_initial input
  rw [same] at d words ⊢
  obtain ⟨u,j,c,_,cap,run,⟨_,built⟩,saved,counts,tokens,frame⟩ :=
    BootProof.selected_counts (input := input) d
  have data : SavedPath.Data tree u :=
    ⟨saved,(PathData.loaded input).transfer fun x lo _ =>
      counts.frame x (.inr (.inr (by omega)))⟩
  have low (x : Word) (hx : x = 16 ∨ x = 24) :
      u.getMem x = (initialState legacy2752 .sign input).getMem x :=
    (frame x (.inl (by rcases hx with rfl|rfl <;> decide))).trans (words x hx)
  have blank : PadZero u := by
    intro x hx
    have := hx.bounds
    exact (frame x (.inr (by omega))).trans (pack.1 x hx)
  have tail := counted built counts (BeforeSeed.initial input)
    ⟨chosenPair tree,⟨d.selected.symm,rfl⟩,tokens,pack.2⟩ blank
    ((frame LOG (by decide)).trans zero) data low h
  exact (FixedSegment.steps run tail).weaken le_rfl (by omega)

#print axioms selected
end Alias29.U2752.LogCap
