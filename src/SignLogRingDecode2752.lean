import SignLogRingFieldRead2752

/-! Preserve the answer and the decoder constants through the paid
preamble. Profile installation leaves the route tail and digits alone. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.RingDigits
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Alias29.Images
open Stores.RingMeta (digitAt)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

variable {s t : MachineState} {a : BitVec 256}

def pre (s : MachineState) := Stores.pay.res.toState (Stores.save.res.toState s)

theorem pre_frame (base : s.getReg .x2 = 0x18d0) (x : Word)
    (outside : x.toNat < 0x18d0 ∨ 0xff6000 ≤ x.toNat) :
    (pre s).getMem x = s.getMem x := by
  let w := Stores.save.res.toState s
  have wb : w.getReg .x2 = 0x18d0 := base
  refine Eq.trans (b := w.getMem x) ?_ ?_
  · change (Stores.pay.res.toState w).getMem x = w.getMem x
    apply Result.toState_getMem_frame
    simp only [Stores.pay.res,List.mem_cons,List.not_mem_nil,or_false]
    rintro y (rfl|rfl|rfl|rfl) <;> simp only [Addr.eval,E.eval,wb] <;>
      rintro rfl <;> exact absurd outside (by decide)
  · change (Stores.save.res.toState s).getMem x = s.getMem x
    apply Result.toState_getMem_frame
    simp only [Stores.save.res,List.mem_cons,List.not_mem_nil,or_false]
    rintro y (rfl|rfl|rfl) <;> simp only [Addr.eval,E.eval,base] <;>
      rintro rfl <;> exact absurd outside (by decide)

theorem pre_words (base : s.getReg .x2 = 0x18d0) (words : Check.Words s a) :
    Check.Words (pre s) a :=
  ⟨(pre_frame base 4160 (by decide)).trans words.1,
    (pre_frame base 4168 (by decide)).trans words.2.1,
    (pre_frame base 4176 (by decide)).trans words.2.2.1,
    (pre_frame base 4184 (by decide)).trans words.2.2.2⟩

theorem after_frame (base : s.getReg .x2 = 0x18d0) (x : Word) (low : x.toNat < 5168) :
    (decode s).getMem x = (Fields.suffix0 0x16dc (pre s)).getMem x := by
  let z := Fields.suffix0 0x16dc (pre s)
  have zb : z.getReg .x2 = 0x18d0 := base
  change (Stores.profile.res.toState z).getMem x = z.getMem x
  apply Result.toState_getMem_frame
  simp only [Stores.profile.res,List.mem_cons,List.not_mem_nil,or_false]
  rintro y (rfl|rfl) <;> simp only [Addr.eval,E.eval,zb] <;>
    rintro rfl <;> exact absurd low (by decide)

theorem matching (b : s.getReg .x2 = 0x18d0) (c : t.getReg .x2 = 0x18d0)
    (x : Check.Words s a) (y : Check.Words t a) (cs : FieldConstants s) (ct : FieldConstants t) :
    (decode t).getMem 4360 = (decode s).getMem 4360 ∧
    ∀ i, i < 47 → (decode t).getByte (digitAt i) = (decode s).getByte (digitAt i) := by
  have u := pre_words b x
  have v := pre_words c y
  constructor
  · rw [after_frame c _ (by decide),after_frame b _ (by decide)]
    exact suffix_bits _ u v
  · intro i hi
    have lo : (alignToDword (digitAt i)).toNat < 5168 := by
      rw [alignToDword_toNat,digitAt,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
      omega
    rw [MachineState.getByte,MachineState.getByte,after_frame c _ lo,after_frame b _ lo]
    exact suffix_byte _ u v (cs.keep fun q h => pre_frame b q (.inr h))
      (ct.keep fun q h => pre_frame c q (.inr h)) i hi

#print axioms pre_frame
#print axioms pre_words
#print axioms after_frame
#print axioms matching
end Alias29.U2752.SignerLog.Scan.TargetStages.RingDigits
