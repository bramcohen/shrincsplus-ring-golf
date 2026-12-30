import SignLogCapReturn2752
import SignLogCapBuilder2752
import SignLogCapInstalled2752

/-! See docs/reduction/SignLogCapHT2Exit2752.md. -/
namespace Alias29.U2752.LogCap
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open SignerLog (image)
open Signer.Scan.Attached.Route (Request Report)
open Uniform2752.Digest (Place Mark)
open Uniform2752.Loop (History)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

variable {entry tree old decoded s t : MachineState} {h : Hash} {mark : Mark}
    {fs : History Place} {i j : ℕ} {p : Place}

def NextHT1 (old decoded : MachineState) (p : Place) (i j : ℕ) (u : MachineState) :=
  Request extra old decoded p (2^25-(i+1)) (26-(j+1)) .ht1 u ∧ HasCounts u

def HitHT2 (h : Hash) (old decoded : MachineState) (p : Place) (i j : ℕ)
    (s : MachineState) : Prop :=
  ∀ t, Report extra p .ht2 s t → HasCounts t → t.getReg .x10 = 1 →
    FixedSegment image h (NextHT1 old decoded p i j) t 0 6850

theorem exit_ht2 (d : ScanAt entry tree h mark fs i j old)
    (req : Request extra old decoded p (2^25-(i+1)) (26-(j+1)) .ht2 s)
    (rep : Report extra p .ht2 s t) (tab : HasCounts t) (hit : HitHT2 h old decoded p i j s) :
    FixedSegment image h (fun u => NextHT1 old decoded p i j u ∨
      Cut (Ready entry tree h mark) (i+1) (j+1) u) t 0 6850 := by
  rcases rep.tag with one|miss
  · exact (hit t rep tab one).bind (b' := 0) (o' := 0) fun _ next => .next (.inl next)
  · have tail := (back_ht2 d req rep tab).exit installed miss
    exact tail.bind (b' := 0) (o' := 6796) fun _ done =>
      (FixedSegment.next (Or.inr done)).weaken le_rfl (by decide)

theorem launch_ht2 (d : ScanAt entry tree h mark fs i j old)
    (req : Request extra old decoded p (2^25-(i+1)) (26-(j+1)) .ht2 s)
    (body : CountedRun h extra p .ht2 s) (hit : HitHT2 h old decoded p i j s) :
    FixedSegment image h (fun u => NextHT1 old decoded p i j u ∨
      Cut (Ready entry tree h mark) (i+1) (j+1) u) s 2100738 715253559 := by
  obtain ⟨t,rep,tab,run⟩ := body
  exact run.bind (b' := 0) (o' := 6850) fun u eq => by
    cases eq
    exact exit_ht2 d req rep tab hit

#print axioms exit_ht2
#print axioms launch_ht2
end Alias29.U2752.LogCap
