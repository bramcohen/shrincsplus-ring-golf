import Alias29FieldFull
namespace Alias29.Images.Fields
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Hot Digest
set_option maxHeartbeats 100000
set_option maxRecDepth 2500

def splice (x y z t : Word) :=
  let a := (x >>> (35 : Nat)) ||| ((y <<< (50 : Nat)) >>> (21 : Nat))
  let b := a ||| ((z &&& 3) <<< (43 : Nat))
  b ||| ((t &&& 1) <<< (45 : Nat))

theorem spliceNat (x y z t : Word) : (splice x y z t).toNat =
    x.toNat/2^35 + y.toNat%2^14*2^29 + z.toNat%4*2^43 + t.toNat%2*2^45 := by
  let a := x >>> (35 : Nat)
  let b := (y <<< (50 : Nat)) >>> (21 : Nat)
  let c := z &&& 3
  let d := t &&& 1
  have ha : a.toNat = x.toNat/2^35 := by rw [show a=x >>> (35 : Nat) from rfl,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
  have hb : b.toNat = y.toNat%2^14*2^29 := by
    unfold b
    rw [BitVec.toNat_ushiftRight,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow]
    omega
  have hc : c.toNat = z.toNat%4 := by unfold c;rw [BitVec.toNat_and];exact Nat.and_two_pow_sub_one_eq_mod _ 2
  have hd : d.toNat = t.toNat%2 := by unfold d;rw [BitVec.toNat_and];exact Nat.and_two_pow_sub_one_eq_mod _ 1
  have hx := x.isLt
  have e : (a ||| b).toNat = x.toNat/2^35 + y.toNat%2^14*2^29 := by
    rw [BitVec.toNat_or,ha,hb,Nat.or_comm,Nat.mul_comm,
      ←Nat.two_pow_add_eq_or_of_lt (show x.toNat/2^35 < 2^29 by omega),Nat.add_comm]
  have f : ((a ||| b) ||| (c <<< (43 : Nat))).toNat =
      x.toNat/2^35 + y.toNat%2^14*2^29 + z.toNat%4*2^43 := by
    rw [BitVec.or_comm,joinNat c (a ||| b) 43 (by omega) (by omega),hc,e,Nat.add_comm]
  let e' := (a ||| b) ||| (c <<< (43 : Nat))
  change (e' ||| (d <<< (45 : Nat))).toNat = _
  rw [BitVec.or_comm,joinNat d e' 45 (by omega) (by unfold e';omega),hd]
  unfold e'
  rw [f,Nat.add_comm]

def routeWord (s : MachineState) := splice (s.getMem 4160) (s.getMem 4168) (s.getMem 4176) (s.getMem 4184)
def route (x : Accepted) : Route := (layout x).2.2.1

theorem routeTwo (x : Accepted) :
    (route x).2.val = (limbs x.val).1.val/2^35 := by
  change (limbs x.val).1.val/512/512/128/16/64 = _
  simp only [Nat.div_div_eq_div_mul];rfl
theorem routeOne (x : Accepted) :
    (route x).1.val = (limbs x.val).1.val/2^29%64 := by
  change (limbs x.val).1.val/512/512/128/16%64 = _
  simp only [Nat.div_div_eq_div_mul];rfl

theorem routeN (s : MachineState) (a : BitVec 256) (h : Check.Words s a)
    (g : good (limbs (answer a))) : (routeWord s).toNat = (route ⟨answer a,g⟩).2.val := by
  obtain ⟨x,y,z,t⟩ := h
  rw [routeTwo, routeWord, spliceNat,x,y,z,t]
  simp only [BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow]
  let n := a.toNat
  change n/2^0%2^64/2^35 + n/2^64%2^64%2^14*2^29 + n/2^128%2^64%4*2^43 + n/2^192%2^64%2*2^45 =
    (n%2^64 + 2^64 * (n/2^64%2^14 + 2^14 * (n/2^64/2^14/2^50%4 + 4*(n/2^64/2^14/2^50/4/2^62%2))))/2^35
  rw [Nat.mod_mod_of_dvd (n/2^64) (by decide : 2^14 ∣ 2^64),
      Nat.mod_mod_of_dvd (n/2^128) (by decide : 4 ∣ 2^64),
      Nat.mod_mod_of_dvd (n/2^192) (by decide : 2 ∣ 2^64)]
  simp only [Nat.div_div_eq_div_mul]
  change n/2^0%2^64/2^35 + n/2^64%2^14*2^29 + n/2^128%4*2^43 + n/2^192%2*2^45 =
    (n%2^64 + 2^64 * (n/2^64%2^14 + 2^14 * (n/2^128%4 + 4*(n/2^192%2))))/2^35
  rw [pow_zero, Nat.div_one]
  generalize n%2^64 = a0
  generalize n/2^64%2^14 = a1
  generalize n/2^128%4 = a2
  generalize n/2^192%2 = a3
  omega
#print axioms routeN
end Alias29.Images.Fields
