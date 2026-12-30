import SignLogHT3SliceEntry2752

/-! Ordinary setup paths in the tree window. See SignLogHT3LeafSeek2752. -/
namespace Alias29.U2752.SignerLog.LeafSeek
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open HT3Return (Path Route topWindow topCut suffix suffix_at)
open SignerLog.Scan.PathWindow (slice_run)
set_option autoImplicit false

theorem short {s t : MachineState} {k c : Nat} (h : Hash)
    (size : image.code.length = 8006) (run : Steps topWindow s k c t) :
    Path h topCut s t k [] ∧ FixedSegment image h (Eq t) s 0 c := by
  have code : CodeAt image 0x5808 (suffix image 0x5808) :=
    suffix_at (by decide) (by decide) (by rw [size]; decide)
  have clear (u : MachineState) (lo : (0x5808 : Word).toNat ≤ u.pc.toNat) :
      u.pc ≠ 0x1010 ∧ ¬ topCut u := by
    constructor
    · intro e; rw [e] at lo; exact absurd lo (by decide)
    · rintro (e|e) <;> rw [e] at lo <;> exact absurd lo (by decide)
  have route : Route topWindow h s t k [] := by
    induction run with
    | refl => exact .refl
    | step op step _ ih => exact .step op step ih
  have steps := (slice_run (cut := topCut) code (fun u lo _ => (clear u lo).2) run).1
  exact ⟨route.lift code clear,.steps steps (.next rfl)⟩

#print axioms short
end Alias29.U2752.SignerLog.LeafSeek
