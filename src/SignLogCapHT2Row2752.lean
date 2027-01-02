import SignLogCapReturn2752
import SignLogCapBuilder2752
import SignLogCapInstalled2752

namespace Alias29.U2752.LogCap
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

section
open SignerLog (image)
open Signer.Scan.Attached.Route (Request Report)
open Uniform2752.Digest (Place Mark)
open Uniform2752.Loop (History)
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
end

section
open Alias29.Contest
open SignerLog (image)
open Signer.Scan.Attached.Route (Request)
open Uniform2752.Digest (Mark)
def LaunchHT2 (entry tree : MachineState) (h : Hash) (mark : Mark) : Index :=
  fun i j s => ∃ fs old decoded p, ScanAt entry tree h mark fs i j old ∧
    Uniform2752.GiveUp.Phys.selectPhys mark fs (h (SaltWire.index entry h i)) = some p ∧
    Request extra old decoded p (2^25-(i+1)) (26-(j+1)) .ht2 s ∧ HasCounts s

def AtHT1 (entry tree : MachineState) (h : Hash) (mark : Mark) : Index :=
  fun i j u => ∃ fs old decoded p, ScanAt entry tree h mark fs i j old ∧
    Uniform2752.GiveUp.Phys.selectPhys mark fs (h (SaltWire.index entry h i)) = some p ∧
    NextHT1 old decoded p i j u

theorem row_ht2 {entry tree t : MachineState} {h : Hash} {mark : Mark} {i j : ℕ}
    (prefixRun : FixedSegment image h (LaunchHT2 entry tree h mark i j) t 0 3075642)
    (parts : ∀ s fs old decoded p, ScanAt entry tree h mark fs i j old →
      Uniform2752.GiveUp.Phys.selectPhys mark fs (h (SaltWire.index entry h i)) = some p →
      Request extra old decoded p (2^25-(i+1)) (26-(j+1)) .ht2 s → HasCounts s →
      CountedRun h extra p .ht2 s ∧ HitHT2 h old decoded p i j s) :
    FixedSegment image h (fun u => AtHT1 entry tree h mark i j u ∨
      Cut (Ready entry tree h mark) (i+1) (j+1) u) t 2100738 718329201 := by
  refine prefixRun.bind (b' := 2100738) (o' := 715253559) ?_
  rintro s ⟨fs,old,decoded,p,d,sel,req,tab⟩
  obtain ⟨body,hit⟩ := parts s fs old decoded p d sel req tab
  refine (launch_ht2 d req body hit).bind (b' := 0) (o' := 0) ?_
  rintro u (next|stop)
  · exact .next (.inl ⟨fs,old,decoded,p,d,sel,next⟩)
  · exact .next (.inr stop)
end

end Alias29.U2752.LogCap
