import Alias29RetryBlocks
namespace Alias29.Images.Retry
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Hot
open ShrincsGolfCandidate.M167_2832.Machine.Rv
set_option maxHeartbeats 110000

def addr (b x : Word) := ((x >>> (6 : Nat)) <<< (3 : Nat)) + b
def set (m : Fields.Mem) (b x : Word) : Fields.Mem :=
  let a := addr b x
  fun i => if i=a then m a ||| ((1 : Word) <<< (x.toNat%64)) else m i

def pair (r y : Word) := (r <<< (9 : Nat)) ||| y
theorem pairEq (r : Fin 412) (y : Fin 512) :
    pair (BitVec.ofNat 64 r.val) (BitVec.ofNat 64 y.val) = BitVec.ofNat 64 (512*r.val+y.val) := by
  apply BitVec.eq_of_toNat_eq
  have hr : (BitVec.ofNat 64 r.val).toNat = r.val := by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have hy : (BitVec.ofNat 64 y.val).toNat = y.val := by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  rw [pair,Fields.joinNat _ _ _ (by rw [hr];omega) (by rw [hy];omega),hr,hy,
    BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mul_comm]
  rfl

theorem address (b x : Nat) (hb : b ≤ 397312) (hx : x < 210944) :
    (addr (BitVec.ofNat 64 b) (BitVec.ofNat 64 x)).toNat = x/64*8+b := by
  rw [addr,BitVec.toNat_add,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show b<2^64 by omega),Nat.mod_eq_of_lt (show x<2^64 by omega),
    Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]

theorem valid (b x : Nat) (hb : b ≤ 397312) (hal : b%8=0) (hx : x < 210944) :
    accessValid (addr (BitVec.ofNat 64 b) (BitVec.ofNat 64 x)) 8 = true := by
  unfold accessValid rangeValid
  rw [Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq,address b x hb hx]
  change x/64*8+b+8 ≤ 16777216 ∧ _
  omega

theorem test (v : Word) (i : Nat) :
    (((v >>> i) &&& (1#64)) != 0#64) = v.getLsbD i := by
  have eq : ((v >>> i) &&& (1#64)) = 0#64 ↔ v.getLsbD i = false := by
    constructor
    · intro h
      have k := congrArg (fun x : Word => x.getLsbD 0) h
      simpa using k
    · intro h
      apply BitVec.eq_of_getLsbD_eq
      intro j hj
      by_cases g : j=0
      · subst j; simp [h]
      · simp [g]
  apply Bool.eq_iff_iff.mpr
  rw [bne_iff_ne,ne_eq,eq]
  simp

theorem settest (u : Word) (i j : Nat) (hj : j < 64) :
    (u ||| (1#64 <<< i)).getLsbD j = (u.getLsbD j || decide (i=j)) := by
  rw [BitVec.getLsbD_or,BitVec.getLsbD_shiftLeft]
  simp only [hj,decide_true,BitVec.getLsbD_one,Bool.true_and]
  by_cases a : j < i
  · simp [a,Ne.symm (Nat.ne_of_lt a)]
  · simp [a,show j-i=0 ↔ i=j by omega]

theorem bit (s t : MachineState) (b x d y : Word) (h : t.mem = set s.mem b x) :
    (forbidden t d y != 0) = ((forbidden s d y != 0) ||
      decide (addr d y = addr b x ∧ x.toNat%64 = y.toNat%64)) := by
  change (((t.getMem (addr d y) >>> (y.toNat%64)) &&& (1#64)) != 0#64) =
    ((((s.getMem (addr d y) >>> (y.toNat%64)) &&& (1#64)) != 0#64) || _)
  rw [test,test,MachineState.getMem,MachineState.getMem,h,set]
  dsimp only
  by_cases e : addr d y = addr b x
  · simp only [e,if_true,true_and]
    exact settest _ _ _ (Nat.mod_lt _ (by decide))
  · simp [e]
#print axioms bit
end Alias29.Images.Retry
