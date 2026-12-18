import Alias29CheckBridge
namespace Alias29.Images.Check
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Hot Digest
set_option maxHeartbeats 100000

def fieldsOut (m c y r : Nat) : Answer :=
  some (BitVec.ofNat 64 m,BitVec.ofNat 64 c,BitVec.ofNat 64 y,BitVec.ofNat 64 r)
def target (x : Accepted) : Answer :=
  fieldsOut (layout x).2.2.2.2.1.val (layout x).1.2.1.val (layout x).1.2.2.1.val (layout x).1.2.2.2.val

theorem slotBits (w : Word) :
    ((w >>> (9 : Nat)) &&& 511) = BitVec.ofNat 64 (w.toNat / 512 % 512) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show w.toNat/512%512 < 2^64 by omega),
      BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  exact Nat.and_two_pow_sub_one_eq_mod _ 9
theorem markBits (w : Word) : rv64_remu w 108098 = BitVec.ofNat 64 (w.toNat % 108098) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show w.toNat%108098 < 2^64 by omega)]
  rfl

theorem valNat (v z raw : Word) :
    val v z raw = let q := carryN v.toNat z.toNat
                  let i := flatIndex q v.toNat raw.toNat
                  fieldsOut (q%108098) (point i).1 (raw.toNat/512%512) (point i).2.1 := by
  unfold val output
  rw [rect,fastNat,slotBits,markBits,quotient,flat]
  rfl
theorem targetEq (a : BitVec 256) (h : good (limbs (answer a))) :
    val (xv a) (xz a) (xraw a) = target ⟨answer a,h⟩ := by
  rw [valNat,xv_nat,xz_nat,xraw_nat,target,mark_layout,col_layout,slot_layout,row_layout]
  rfl
noncomputable def expected (a : BitVec 256) : Answer := by
  classical
  exact if h : good (limbs (answer a)) then target ⟨answer a,h⟩ else none
theorem spec {s : MachineState} {a : BitVec 256}
    (hr : At s 16775792 ro) (h : Words s a) : A0 s = expected a := by
  have hg := gateEq (xv a) (xw a) (xz a) (xraw a)
  rw [xv_nat,xw_nat,xz_nat] at hg
  rw [gate_at hr h,expected]
  split
  · rename_i h'
    exact (hg.1 h').trans (targetEq a h')
  · rename_i h'
    exact hg.2 h'

theorem full {s : MachineState} {a : BitVec 256} {im : Image} {p : Word}
    (code : Here im p) (hp : s.pc = p) (hr : At s 16775792 ro) (h : Words s a) :
    Runs im s 119 (expected a) := by
  rw [←spec hr h]
  exact part0 code s (by rw [hp,pc,show BitVec.ofNat 64 (4*0)=0#64 from rfl,BitVec.add_zero])
theorem sign {s : MachineState} {a : BitVec 256}
    (hp : s.pc = Sign.PC_CODE_check_hmsg) (hr : At s 16775792 ro) (h : Words s a) :
    Runs Sign.image s 119 (expected a) := full Sections.sign_CODE_check_hmsg_at hp hr h
theorem verify {s : MachineState} {a : BitVec 256}
    (hp : s.pc = Verify.PC_CODE_check_hmsg) (hr : At s 16775792 ro) (h : Words s a) :
    Runs Verify.image s 119 (expected a) := full Sections.verify_CODE_check_hmsg_at hp hr h
#print axioms sign
#print axioms verify
end Alias29.Images.Check
