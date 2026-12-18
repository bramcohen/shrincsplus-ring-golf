import Alias29Scanner
import Alias29Map

namespace Alias29.Images.Hot
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option maxHeartbeats 500000

def Consts (s : MachineState) :=
  s.getReg .x3 = 1125832914180000#64 ∧ s.getReg .x4 = 4611602113846453125#64 ∧
  s.getReg .x13 = 9223204227692906250#64 ∧ s.getReg .x14 = 87300939375#64 ∧
  s.getReg .x15 = 274941996890625#64 ∧ s.getReg .x16 = 33546#64 ∧
  s.getReg .x17 = 432608196#64 ∧ s.getReg .x24 = 108098#64
def tableWord (i : Nat) := 128*(i%39)+79872*(i/39)
def Table (s : MachineState) :=
  ∀ i : Nat, i < 5265 → (s.getWord32 (BitVec.ofNat 64 (16736256+4*i))).toNat = tableWord i

def gateN (v w z : Nat) :=
  v / 87300939375 < 12896 ∧ w / 274941996890625 < 16773 ∧ z / 274941996890625 < 33546 ∧
  v / 87300939375 * 33546 + z / 274941996890625 < 432608196

def carryN (v z : Nat) := v / 87300939375 * 33546 + z / 274941996890625

theorem quotient (v z : Word) :
    (rv64_divu v 87300939375#64 * 33546#64 + rv64_divu z 274941996890625#64).toNat =
      carryN v.toNat z.toNat := by
  change (v / 87300939375#64 * 33546#64 + z / 274941996890625#64).toNat = _
  rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_udiv, BitVec.toNat_udiv]
  have a := v.isLt
  have b := z.isLt
  generalize v.toNat = x at *
  generalize z.toNat = y at *
  change (x/87300939375*33546 % 2^64 + y/274941996890625) % 2^64 = _
  rw [Nat.mod_eq_of_lt (show x/87300939375*33546 < 2^64 by omega),
      Nat.mod_eq_of_lt (show x/87300939375*33546 + y/274941996890625 < 2^64 by omega)]
  rfl

theorem skip (x y : Word) (r : Bool) :
    (if !BitVec.ult x y then false else r) = true ↔ x.toNat < y.toNat ∧ r = true := by
  by_cases hx : x.toNat < y.toNat <;> simp [BitVec.ult,hx]

theorem gate_iff (s : MachineState) (hc : Consts s) (v w z raw : Word) :
    gates s v w z raw = true ↔ gateN v.toNat w.toNat z.toNat ∧
      positioned s (BitVec.ofNat 64 (carryN v.toNat z.toNat)) v raw = true := by
  obtain ⟨h3,h4,h13,h14,h15,h16,h17,_⟩ := hc
  have e : rv64_divu v 87300939375#64 * 33546#64 + rv64_divu z 274941996890625#64 =
      BitVec.ofNat 64 (carryN v.toNat z.toNat) := by
    rw [←quotient,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  unfold gates
  dsimp only
  rw [h3,h4,h13,h14,h15,h16,h17]
  simp only [skip]
  rw [quotient,e]
  unfold gateN
  simp only [Nat.div_lt_iff_lt_mul (by decide : 0 < 87300939375),
    Nat.div_lt_iff_lt_mul (by decide : 0 < 274941996890625)]
  simp only [←and_assoc]
  rfl

theorem divide (a b : Word) (hb : b ≠ 0#64) : (rv64_divu a b).toNat = a.toNat / b.toNat := by
  rw [rv64_divu,if_neg (by simpa using hb),BitVec.toNat_udiv]

theorem zone_row (s : MachineState) (n raw mark : Word) :
    zone0 s n raw mark =
      hit s (BitVec.ofNat 64 (Alias29.point n.toNat).2.1) raw mark := by
  unfold zone0 zone1 zone2 Alias29.point
  simp only [BitVec.ult,decide_eq_true_eq]
  split
  · rename_i h
    change n.toNat < 223142400 at h
    rw [if_pos h]
    congr 1
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add,divide _ _ (by decide),BitVec.toNat_ofNat,Nat.div_div_eq_div_mul, show (0 : Word).toNat = 0 by rfl,Nat.zero_add]
    rfl
  · rename_i h
    change ¬n.toNat < 223142400 at h
    rw [if_neg h]
    have hd : (n-223142400).toNat = n.toNat - 223142400 := BitVec.toNat_sub_of_le (by exact Nat.le_of_not_gt h)
    simp only [hd]
    split
    · rename_i h1
      change n.toNat - 223142400 < 8186880 at h1
      rw [if_pos (show n.toNat < 231329280 by omega)]
      congr 1
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add,divide _ _ (by decide),BitVec.toNat_ofNat,hd,Nat.div_div_eq_div_mul, show (0 : Word).toNat = 0 by rfl,Nat.zero_add]
      rfl
    · rename_i h1
      change ¬n.toNat - 223142400 < 8186880 at h1
      rw [if_neg (show ¬n.toNat < 231329280 by omega)]
      have hd' : (n-223142400-8186880).toNat = n.toNat - 231329280 := by
        rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def,hd]; exact Nat.le_of_not_gt h1),hd,Nat.sub_sub]
        rfl
      simp only [hd']
      split
      · rename_i h2
        change n.toNat - 231329280 < 78720000 at h2
        rw [if_pos (show n.toNat < 310049280 by omega)]
        congr 1
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add,divide _ _ (by decide),BitVec.toNat_ofNat,hd',Nat.div_div_eq_div_mul]
        rfl
      · rename_i h2
        change ¬n.toNat - 231329280 < 78720000 at h2
        rw [if_neg (show ¬n.toNat < 310049280 by omega)]
        congr 1
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add,divide _ _ (by decide),BitVec.toNat_ofNat,
          BitVec.toNat_sub_of_le (by rw [BitVec.le_def,hd'];exact Nat.le_of_not_gt h2),
          hd',Nat.sub_sub,Nat.div_div_eq_div_mul]
        rfl
end Alias29.Images.Hot
