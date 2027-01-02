import SignLogBuilderBanks2752
import SignPathHandoff

/-! Carry a lower build to the selected path and actual handoff, or retain
the top bank on the path that returns zero. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Attached (Layer Inputs Handoff)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

variable {l : Layer} {s t u z : MachineState} {r k : Nat} {p : Lower.Pairs}

def CallBanks (l : Layer) (t : MachineState) :=
  TopBank t ∧ incomingBank l t ∧ nextBank l t

theorem CallBanks.move (b : CallBanks l s) (f : BankFrame s t) : CallBanks l t :=
  ⟨f.top b.1,f.incoming b.2.1,f.lower (l := l) b.2.2⟩

theorem BankFrame.handoff (out : Handoff l r k p s z) (room : k ≤ 32) :
    BankFrame s z := by
  intro q lo _
  have cursor := Lower.dst_nat room
  have bound := Attached.mark_bounds l
  refine out.frame q ⟨⟨.inr (by omega),?_⟩,?_,.inr (by omega)⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro (rfl|rfl|rfl|rfl|rfl) <;> cases l <;> exact absurd lo (by decide)
  · rintro rfl
    exact absurd lo (by decide)

theorem BankFrame.suffix (path : HT3.PathFrame s t)
    (out : Handoff l r k p s z) (room : k ≤ 32) : BankFrame t z := by
  intro q lo hi
  exact (BankFrame.handoff out room q lo hi).trans (BankFrame.of_path path q lo hi).symm

theorem CallBanks.selected (b : CallBanks l s) (a : Inputs l r k p s)
    (path : HT3.PathFrame s t) (out : Handoff l r k p s z) :
    (∀ j, j < Attached.count l →
      (OwnerCodec.bytes (Attached.markValue l s j)).toNat < 2^121 * 131) ∧
    TopBank t ∧ TopBank z ∧ nextBank l z := by
  have room := a.room
  have mid := b.move (BankFrame.of_path path)
  have last := mid.move (BankFrame.suffix path out (by omega))
  exact ⟨incomingBank.marks b.2.1 a.leaf,mid.1,last.1,last.2.2⟩

theorem CallBanks.stopped (b : CallBanks l s)
    (mem : ∀ q, z.getMem q = s.getMem q) : TopBank z :=
  (b.move (t := z) (fun q _ _ => mem q)).1

theorem passHT2 (b : TopBank z ∧ nextBank .ht2 z) : TopBank z ∧ incomingBank .ht1 z := b

theorem passHT1 (b : TopBank z ∧ nextBank .ht1 z) : TopBank z ∧ incomingBank .ht0 z := b

theorem passHT0 (b : TopBank z ∧ nextBank .ht0 z) (f : BankFrame z u) :
    TopBank u ∧ ∀ j d, (OwnerCodec.bytes
      (Reveal.lowerValue u (OwnerFinish.bank j d))).toNat < 2^121 * 131 :=
  ⟨f.top b.1,LowerBank.choices (f.lower (l := .ht0) b.2)⟩

#print axioms CallBanks.move
#print axioms BankFrame.handoff
#print axioms BankFrame.suffix
#print axioms CallBanks.selected
#print axioms CallBanks.stopped
#print axioms passHT2
#print axioms passHT1
#print axioms passHT0
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
