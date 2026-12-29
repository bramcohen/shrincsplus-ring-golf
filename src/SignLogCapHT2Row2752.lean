import SignLogCapHT2Exit2752

/-! See docs/reduction/SignLogCapHT2Row2752.md. -/
namespace Alias29.U2752.LogCap
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.Contest
open SignerLog (image)
open Signer.Scan.Attached.Route (Request)
open Uniform2752.Digest (Place Mark)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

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

#print axioms row_ht2
end Alias29.U2752.LogCap
