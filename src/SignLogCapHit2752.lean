import SignLogCapHT2Row2752
import SignLogPathReport2752

/-! See docs/reduction/SignLogCapHit2752.md. -/
namespace Alias29.U2752.LogCap
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open SignerLog (image)
open Alias29.Contest
open Signer.Scan.Attached.Route (Request Report)
open Uniform2752.Digest (Place Mark)
open Uniform2752.Loop (History)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

variable {entry tree old decoded s t : MachineState} {h : Hash} {mark : Mark}
    {fs : History Place} {i j : ℕ} {p : Place}

theorem hit_ht2 (h : Hash)
    (req : Request extra old decoded p (2^25-(i+1)) (26-(j+1)) .ht2 s) :
    HitHT2 h old decoded p i j s := by
  intro t rep tab one
  obtain ⟨u,k,c,_,run,_,cost,path,next,_⟩ := SignerLog.Scan.PathWindow.report req rep one
  have bound : c ≤ 6850 := cost
  have go : NextHT1 old decoded p i j u := ⟨next,carry_handoff path tab⟩
  exact (FixedSegment.steps run (FixedSegment.next go)).weaken le_rfl bound

theorem ht2 (d : ScanAt entry tree h mark fs i j old)
    (req : Request extra old decoded p (2^25-(i+1)) (26-(j+1)) .ht2 s)
    (body : CountedRun h extra p .ht2 s) :
    FixedSegment image h (fun u => NextHT1 old decoded p i j u ∨
      Cut (Ready entry tree h mark) (i+1) (j+1) u) s 2100738 715253559 :=
  launch_ht2 d req body (hit_ht2 h req)

theorem ht2_row {entry tree t : MachineState} {h : Hash} {mark : Mark} {i j : ℕ}
    (prefixRun : FixedSegment image h (LaunchHT2 entry tree h mark i j) t 0 3075642)
    (parts : ∀ s fs old decoded p, ScanAt entry tree h mark fs i j old →
      Uniform2752.GiveUp.Phys.selectPhys mark fs (h (SaltWire.index entry h i)) = some p →
      Request extra old decoded p (2^25-(i+1)) (26-(j+1)) .ht2 s → HasCounts s →
      CountedRun h extra p .ht2 s) :
    FixedSegment image h (fun u => AtHT1 entry tree h mark i j u ∨
      Cut (Ready entry tree h mark) (i+1) (j+1) u) t 2100738 718329201 :=
  row_ht2 prefixRun fun s fs old decoded p d sel req tab =>
    ⟨parts s fs old decoded p d sel req tab,hit_ht2 h req⟩

#print axioms hit_ht2
#print axioms ht2
#print axioms ht2_row
end Alias29.U2752.LogCap
