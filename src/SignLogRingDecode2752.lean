import SignLogRingDigits2752
import SignLogRingConstants2752
import Alias29FieldMeta
import Alias29CheckBridge
namespace Alias29.U2752.SignerLog.Scan.TargetStages.RingDigits
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.Images
open Alias29.U2752.Signer.Scan.Stores.RingMeta (digitAt)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

variable {s t : MachineState} {a : BitVec 256}

theorem suffix_tail (base : Word) (s : MachineState) :
    (Fields.suffix0 base s).getMem 4360 = Fields.routeWord s := rfl

theorem suffix_bits (base : Word) (x : Check.Words s a) (y : Check.Words t a) :
    (Fields.suffix0 base t).getMem 4360 = (Fields.suffix0 base s).getMem 4360 := by
  rw [suffix_tail,suffix_tail,Fields.routeWord,Fields.routeWord,
    x.1,x.2.1,x.2.2.1,x.2.2.2,y.1,y.2.1,y.2.2.1,y.2.2.2]

theorem suffix_byte (base : Word) (x : Check.Words s a) (y : Check.Words t a)
    (cs : FieldConstants s) (ct : FieldConstants t) (i : ℕ) (hi : i < 47) :
    (Fields.suffix0 base t).getByte (digitAt i) =
      (Fields.suffix0 base s).getByte (digitAt i) := by
  have fr : Fields.front t = Fields.front s := by
    rw [Fields.front,Fields.front,y.2.1,x.2.1]
  have md : Fields.mid t = Fields.mid s := by
    unfold Fields.mid Fields.limbW Fields.limbZ
    rw [y.2.2.1,y.2.2.2,x.2.2.1,x.2.2.2]
  change extractByte ((Fields.suffix0 base t).mem (alignToDword (digitAt i))) (byteOffset (digitAt i)) =
    extractByte ((Fields.suffix0 base s).mem (alignToDword (digitAt i))) (byteOffset (digitAt i))
  rw [Fields.collect base t ct.alphabet ct.divisor,Fields.collect base s cs.alphabet cs.divisor,fr,md]
  exact seq_byte _ _ _ _ i hi
end
section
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
end
end Alias29.U2752.SignerLog.Scan.TargetStages.RingDigits
