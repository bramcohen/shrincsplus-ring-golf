import SignRouteTipRightDraw

/-! Both tips of each sibling pair have parent modulus one.
Recover the right destination from the same installation words
used for descent. -/
namespace Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LowerFrames (FreshTip cut addr lists seekPC leafIndex)
open TopSeek (word Kept AfterZero)
open RingRows (Run)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

variable {l : Layer} {j i : Nat} {r u s t z v y x m w f g b c d e q : MachineState}
  {h : Hash} {a : BitVec 256}
open LowerLeaf.All (Available)

theorem Siblings.modulus (pair : Siblings l j) : LowerFrames.modulus l j = 1 := by
  have lo := pair.tips
  have hi := pair.inner
  cases l <;> simp only [LowerFrames.modulus,LowerFrames.schedule,LowerFrames.count,
    LowerFrames.choose] at lo hi ⊢ <;> split_ifs <;> first | rfl | omega

private theorem Siblings.link_right (pair : Siblings l j) :
    ((((LowerFrames.w (2*j+1) >>> (1 : Nat)) <<< (6 : Nat)) + 0x92000).truncate 32).zeroExtend 64 =
      addr ((2*j+1)/2) := by
  have size := pair.hi.trans_le (LowerFrames.count_le l)
  apply BitVec.eq_of_toNat_eq
  rw [LowerFrames.addr_nat (by omega),LowerFrames.base,BitVec.truncate_eq_setWidth,
    BitVec.zeroExtend,BitVec.toNat_setWidth,BitVec.toNat_setWidth,BitVec.toNat_add,
    BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,
    bv_ofNat_toNat_of_lt (by omega),show (0x92000 : Word).toNat = 0x92000 from rfl]
  omega

theorem RightDraw.installed (right : RightDraw h l j a b c d e q)
    (before : InstalledPair s b j) : InstalledPair s q j := by
  intro n pick off ho
  have size := right.cross.pair.hi.trans_le (LowerFrames.count_le l)
  have cur := LowerFrames.addr_nat (j := n) (by omega)
  unfold LowerFrames.base at cur
  have lim : off.toNat < 64 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases ho with rfl|rfl|rfl|rfl|rfl <;> decide
  have added : (addr n + off).toNat = (addr n).toNat + off.toNat :=
    BitVec.toNat_add_of_lt (by omega)
  exact (right.mem _ (.inr (by omega))).trans (right.cross.installed before n pick off ho)

theorem RightDraw.empty (right : RightDraw h l j a b c d e q)
    (init : Initial l r u s) (before : InstalledPair s b j) :
    EmptyFrame l (2*j+1) q := by
  have mem := right.installed before
  have pair := right.cross.pair
  have lo := pair.lo
  apply emptyFrame init (by omega) pair.hi right.done.node pair.link_right
  rw [show (2*j+1)/2 = j by omega]
  rintro _ (rfl|rfl|rfl)
  · simpa using mem _ (.inr rfl) 0 (by decide)
  · exact mem _ (.inr rfl) 16 (by decide)
  · exact mem _ (.inl rfl) 8 (by decide)

theorem RightDraw.vacant (right : RightDraw h l j a b c d e q)
    (init : Initial l r u s) (before : InstalledPair s b j)
    (live : Available l u b) (index : b.getMem 0x2008 = r.getReg .x11) :
    let i := leafIndex l (2*j+1)
    Vacant l (addr (2*j+1)) (lists l (2*j+1))
      (Fresh.result l h i (r.getReg .x11) (Fresh.limb u i)) q ∧
    TopHash.parent q = addr j := by
  have empty := right.empty init before
  have mode := (right.kept.regs _ (by decide)).trans right.cross.draw.mode
  refine ⟨right.done.vacant ((right.cross.available live).after_seek right.kept)
    (right.index.trans index) mode empty ?_,empty.parent.trans ?_⟩
  · rw [show (2*j+1)/2 = j by omega]
    exact right.cross.pair.modulus
  · rw [show (2*j+1)/2 = j by omega]

#print axioms Siblings.modulus
#print axioms RightDraw.installed
#print axioms RightDraw.vacant
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip
