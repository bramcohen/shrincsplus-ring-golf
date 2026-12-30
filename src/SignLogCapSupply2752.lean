import SignLogCapComplete2752
import SignLogCapLowerRows2752

/-! See docs/reduction/SignLogCapSupply2752.md. -/
namespace Alias29.U2752.LogCap
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open SignerLog (image sub)
open Uniform2752.Digest (Mark)
set_option autoImplicit false
set_option maxRecDepth 16000

theorem supplied {z tree : MachineState} {h : Hash} {mark : Mark}
    (start : ∀ i j t, Pay z tree h mark i j t →
      FixedSegment image h (LaunchHT2 z tree h mark i j) t 0 3075642)
    (parts : ∀ i j l, Supply z tree h mark i j l)
    (owner : ∀ i j t, AtRing z tree h mark i j t →
      FixedSegment image h (Cut (Ready z tree h mark) (i+1) (j+1)) t 2746229 688266438) :
    PaidRows z tree h mark (AtHT0 z tree h mark) (AtRing z tree h mark) :=
  ⟨start,fun i j => parts i j .ht2,
    fun i j _ a => ht1_row a (parts i j .ht1),
    fun i j _ a => ht0_row a (parts i j .ht0),owner⟩

#print axioms supplied
end Alias29.U2752.LogCap
