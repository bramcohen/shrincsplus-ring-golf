import SignLogScanBanks2752
import SignInitialZero
import HT3LaunchLazyPool2752

/-! The HT0 buffer is read before the first HT0 build. Preserve its initial
zero contents across the legacy HT3 leaf call, including the port stores. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

variable {s t : MachineState} {sk : SecretKey} {h : Hash}

def BootZero (s : MachineState) : Prop :=
  ∀ a : Word, 0x800000 ≤ a.toNat → a.toNat < 0x806a50 → s.getMem a = 0

theorem BootZero.initial (sub : Submission) (input : ShrincsGolf.Input sub.sizes .sign)
    (hk : sub.layout.secretKey = 0) (hm : sub.layout.message = 48)
    (base : 0x806a50 ≤ Riscv.dataBase (sub.image .sign))
    (data : Riscv.dataBase (sub.image .sign) + (sub.image .sign).data.length + 8 < 2^64) :
    BootZero (initialState sub .sign input) := by
  intro a lo hi
  exact initialState_sign_getMem_zero sub input a hk hm (by omega) (by omega) data

theorem BootZero.move (z : BootZero s) (f : LowerLeaf.All.Buffer .ht0 s t) : BootZero t :=
  fun a lo hi => (f a lo hi).trans (z a lo hi)

theorem BootZero.lower (z : BootZero s) : LowerBank .ht0 s := by
  intro d hd k hk
  have lt := LowerLeaf.slot_lt hd (k := k) (by unfold LowerLeaf.rounds; omega)
  have eq (p : Word) (hp : p.toNat ≤ 16) :
      s.getMem (LowerLeaf.markAddr .ht0 (LowerLeaf.slot .ht0 d k) + p) = 0 := by
    apply z
    all_goals
      rw [LowerLeaf.mark_nat .ht0 lt p hp]
      rw [show LowerLeaf.buf .ht0 = 0x800000 from rfl]
      omega
  have zero := eq 0 (by decide)
  rw [add_zero] at zero
  unfold Reveal.lowerValue
  rw [zero,eq 8 (by decide),eq 16 (by decide)]
  decide

def StartupBanks (s : MachineState) := TopBank s ∧ LowerBank .ht0 s

theorem StartupBanks.move (a : StartupBanks s) (f : BankFrame s t) : StartupBanks t :=
  ⟨f.top a.1,f.lower a.2⟩

theorem startupOfBuilt (pc : s.pc = 0x5808) (zero : s.getReg .x11 = 0)
    (key : readBuffer s 0 32 = sk) (z : BootZero s)
    (built : Signer.HT3Coeff.Built h sk s t) : StartupBanks t := by
  obtain ⟨v,first,out⟩ := TopCall.signer.call pc
  obtain ⟨w,_,done⟩ := LeafAll.tree .sign out.pc ((out.regs _ (by decide)).trans zero)
    (out.seed key) h
  have ret : w.pc = 0x5808 + 0x10 := by rw [done.pc,out.ra]; rfl
  obtain ⟨u,last,p⟩ := TopCall.signer.ports ret
  have run := ((Alias29.U2752.Retained.ordinary (h := h) first).trans
    (Alias29.U2752.Retained.tree done).trace).trans (Alias29.U2752.Retained.ordinary last)
  have eq := run.unique built.stores.trace
  subst u
  refine ⟨topBankOfBuilt built,BootZero.lower ?_⟩
  intro a lo hi
  rw [p.frame a (by rintro rfl; exact absurd lo (by decide))
    (by rintro rfl; exact absurd lo (by decide))]
  have outside : LeafAll.OutsideGroups .sign 0 a := by
    unfold LeafAll.OutsideGroups LeafPoly.OutsideCoeffs LeafPoly.OutsideAnswers
      LeafAll.OutsideLoop LeafMark.Outside
    exact ⟨⟨.inr (by omega),.inr (by omega)⟩,
      ⟨⟨.inr (.inl (by omega)),fun _ => ⟨.inl (by omega),.inl (by omega)⟩⟩,
        .inr (by omega)⟩,by omega,.inr (by omega)⟩
  rw [done.frame a outside,out.frame a (by rintro rfl; exact absurd lo (by decide))
    (by rintro rfl; exact absurd lo (by decide))]
  exact z a lo hi

open Alias29.U2752.HT3.Launch.Group.Lazy (base base_mono)

theorem poolEnd : base 824 = 0x4d7210 := by decide +kernel

theorem poolBelowBoot {j : Nat} (hj : j < 824) :
    0xc0000 ≤ base j ∧ base j + 72 * Alias29.U2752.HT3.Frames.capacity j ≤ 0x4d7210 := by
  have hi := base_mono (show j+1 ≤ 824 from hj)
  rw [poolEnd,base] at hi
  exact ⟨base_mono (Nat.zero_le j),hi⟩

#print axioms BootZero.initial
#print axioms BootZero.move
#print axioms BootZero.lower
#print axioms StartupBanks.move
#print axioms startupOfBuilt
#print axioms poolEnd
#print axioms poolBelowBoot
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
