import SignLogCapExit2752
import SignLogCapTables2752
import SignMenuRouteFrame

/-! See docs/reduction/SignLogCapReturn2752.md. -/
namespace Alias29.U2752.LogCap
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.Scan.Attached.Route (Report Request)
open Uniform2752.Digest (Place Mark)
open Uniform2752.Loop (History)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

def extra (x : Word) : Prop :=
  (Signer.Scan.SavedPath.region x ∨ (x = 16 ∨ x = 24) ∨ PackWord x) ∨
    ∃ k : ℕ, k ≤ 26 ∧ x = BitVec.ofNat 64 (0x58200 + 8*k)

theorem back_ht2 {entry tree old decoded s t : MachineState} {h : Hash} {mark : Mark}
    {fs : History Place} {i j : ℕ} {p : Place}
    (d : ScanAt entry tree h mark fs i j old)
    (req : Request extra old decoded p (2^25-(i+1)) (26-(j+1)) .ht2 s)
    (rep : Report extra p .ht2 s t) (tab : HasCounts t) : Back entry tree h mark fs i j p .ht2 t := by
  have a := req.toSaved.move rep.frame rep.base
  have live := d.live
  unfold Active at live
  refine ⟨rep.back,rep.base,d.live,d.order,?_,?_,d.length,?_,?_,a.row⟩
  · have ix := a.index (by omega)
    rw [show 2^25 - (2^25-(i+1)) = i+1 by omega] at ix
    exact ix
  · have count := a.paid
    omega
  · apply d.both.frame
    rintro x (row|pair|log)
    · exact a.keep x (.inr (.inl row))
    · exact a.keep x (.inr (.inr pair))
    · exact a.extra x (.inr log)
  · apply d.carry.of_counts tab
    rintro x (retry|other)
    · exact a.keep x (.inl retry)
    · exact a.extra x (.inl other)

#print axioms back_ht2
end Alias29.U2752.LogCap
