import Alias29CheckRun
import Alias29HotData
namespace Alias29.Images.Check
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Hot
set_option maxHeartbeats 70000

theorem fastSum (i x y b c : Nat) (hi : i < 29) (hx : x < 39) (hy : y < 135) (hb : b < 128) (hc : c < 16) :
   (((i*10782720%2^64 + b)%2^64 + x*2^7%2^64)%2^64 +
    (y*2^4%2^64+c)%2^64*4992%2^64)%2^64 =
    i*10782720 + (128*x+79872*y) + b + c*4992 := by
  rw [Nat.mod_eq_of_lt (show i*10782720 < 2^64 by omega),
      Nat.mod_eq_of_lt (show x*2^7 < 2^64 by omega),
      Nat.mod_eq_of_lt (show y*2^4 < 2^64 by omega),
      Nat.mod_eq_of_lt (show i*10782720+b < 2^64 by omega),
      Nat.mod_eq_of_lt (show y*2^4+c < 2^64 by omega),
      Nat.mod_eq_of_lt (show (y*2^4+c)*4992 < 2^64 by omega),
      Nat.mod_eq_of_lt (show i*10782720+b+x*2^7 < 2^64 by omega),
      Nat.mod_eq_of_lt (show i*10782720+b+x*2^7+(y*2^4+c)*4992 < 2^64 by omega)]
  omega

theorem fastNat (v raw q : Word) :
    (fastIndex v raw q 108098).toNat = indexN q.toNat v.toNat raw.toNat := by
  unfold fastIndex indexN tableWord
  dsimp only
  rw [BitVec.toNat_add,BitVec.toNat_add,BitVec.toNat_add,BitVec.toNat_mul,BitVec.toNat_mul,
      BitVec.toNat_add,BitVec.toNat_shiftLeft,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,Nat.shiftLeft_eq,low7,low4]
  rw [Nat.mod_mod_of_dvd v.toNat (by decide : 39 ∣ 5265),
    show v.toNat%5265/39 = v.toNat/39%135 by omega]
  exact fastSum (q.toNat/108098%29) (v.toNat%39) (v.toNat/39%135) (raw.toNat/2^18%128)
    (raw.toNat/2^25%16) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
    (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))

def pos (p : Nat × Nat × Nat) (m y : Word) : Answer :=
  some (m,BitVec.ofNat 64 p.1,y,BitVec.ofNat 64 p.2.1)
theorem resultNat (n w r c d m y : Word) (hw : w ≠ 0#64) (hr : r ≠ 0#64) :
    result n w r c d m y =
    some (m,BitVec.ofNat 64 (c.toNat + n.toNat / r.toNat % w.toNat),y,
      BitVec.ofNat 64 (d.toNat + n.toNat / r.toNat / w.toNat)) := by
  unfold result
  dsimp only
  congr 3
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add,BitVec.toNat_ofNat]
    rw [rv64_remu,if_neg (by simpa using hw),BitVec.toNat_umod]
    rw [divide _ _ hr]
  · congr 1
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,divide _ _ hw,divide _ _ hr]
theorem rect (n m y : Word) : rect0 n m y = pos (Alias29.point n.toNat) m y := by
  unfold rect0 rect1 rect2 Alias29.point
  simp only [BitVec.ult,decide_eq_true_eq]
  split
  · rename_i h
    change n.toNat < 223142400 at h
    rw [if_pos h]
    rw [resultNat _ _ _ _ _ _ _ (by decide) (by decide)]
    try simp only [show (0 : Word).toNat = 0 by rfl, Nat.zero_add]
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
      rw [resultNat _ _ _ _ _ _ _ (by decide) (by decide),hd]
      try simp only [show (0 : Word).toNat = 0 by rfl, Nat.zero_add]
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
        rw [resultNat _ _ _ _ _ _ _ (by decide) (by decide),hd']
        try simp only [show (0 : Word).toNat = 0 by rfl, Nat.zero_add]
        rfl
      · rename_i h2
        change ¬n.toNat - 231329280 < 78720000 at h2
        rw [if_neg (show ¬n.toNat < 310049280 by omega)]
        rw [resultNat _ _ _ _ _ _ _ (by decide) (by decide),
          BitVec.toNat_sub_of_le (by rw [BitVec.le_def,hd'];exact Nat.le_of_not_gt h2),hd',Nat.sub_sub]
        try simp only [show (0 : Word).toNat = 0 by rfl, Nat.zero_add]
        rfl
end Alias29.Images.Check
