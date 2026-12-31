import Alias29ExternalEvent
import Alias29HeaderJoin
namespace Short2755.Primary.RootGame.Alias29.Event
open Contacts PhysicalRanks
open _root_.Alias29.Digest (Ticket)
open _root_.Alias29.Header.Price (endpoint volume reads)
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 8000
open _root_.Alias29.Alphabet (takeLow)
def rev (n : ℕ) (x : Fin (2^n)) := (BitVec.ofFin x).reverse.toFin

theorem reverse_bit (n j : ℕ) (h : j < n) (x : Fin (2^n)) :
    (rev n x).val.testBit j = x.val.testBit (n-1-j) := by
  change (BitVec.ofFin x).reverse.toNat.testBit j = _
  rw [BitVec.testBit_toNat,BitVec.getLsbD_reverse,BitVec.getMsbD_eq_getLsbD,
    decide_eq_true h,Bool.true_and,←BitVec.testBit_toNat]
  rfl

theorem involutive (n : ℕ) (x : Fin (2^n)) : rev n (rev n x) = x := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases h : j < n
  · rw [reverse_bit n j h,reverse_bit n _ (by omega),show n-1-(n-1-j)=j by omega]
  · have hp := Nat.pow_le_pow_right (by decide : (0:ℕ)<2) (by omega : n ≤ j)
    rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (rev n (rev n x)).isLt hp),
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le x.isLt hp)]
def reverseBits (n : ℕ) : Fin (2^n) ≃ Fin (2^n) := ⟨rev n,rev n,involutive n,involutive n⟩

abbrev Fresh := Fin (2^27)
abbrev Prefix (k : Fin 3) := Fin (volume (width k))
abbrev Other (k : Fin 3) := Fin (2^(2-k.val))
abbrev Packed (k : Fin 3) := Prefix k × (Fresh × Column) × Paths.Vector11 × Other k
def rootBits (k : Fin 3) : Fin 64 ≃ Fin (width k) × Other k :=
  (finCongr (show 64 = 2^(2-k.val)*width k by fin_cases k <;> decide)).trans (takeLow _ _)
def routeBits : Fin (2^46) ≃ Fin (2^17) × Fresh × Bool × Bool :=
  (takeLow (2^17) (2^29)).trans (Equiv.prodCongr (reverseBits 17)
    ((takeLow (2^27) 4).trans (Equiv.prodCongr (reverseBits 27)
      ((takeLow 2 2).trans (Equiv.prodCongr finTwoEquiv finTwoEquiv)))))
def regroup (k : Fin 3) :
    ((Fin (width k) × Other k) × Fin (2^17) × Fresh × Bool × Bool) ×
      Paths.Vector11 × Fin 255 ≃ Packed k where
  toFun | (((o,r),p,w,a,b),v,z) => (finProdFinEquiv (o,p),(w,a,b,rankEquiv.symm z),v,r)
  invFun | (p,(w,a,b,z),v,r) => ((((finProdFinEquiv.symm p).1,r),(finProdFinEquiv.symm p).2,w,a,b),v,rankEquiv z)
  left_inv := by rintro ⟨⟨⟨o,r⟩,p,w,a,b⟩,v,z⟩;simp
  right_inv := by rintro ⟨p,⟨w,a,b,z⟩,v,r⟩;simp;exact Prod.ext (finProdFinEquiv.apply_symm_apply p) rfl

def pack (k : Fin 3) : Ticket ≃ Packed k :=
  (Equiv.prodCongr (Equiv.prodCongr (rootBits k) routeBits) Paths.splitRanks).trans (regroup k)
theorem pack_fst (k : Fin 3) (x : Ticket) :
    (pack k x).1 = finProdFinEquiv ((rootBits k x.1.1).1,(routeBits x.1.2).1) := rfl
theorem pack_more (k : Fin 3) (x : Ticket) :
    (pack k x).2.1 = ((routeBits x.1.2).2.1,(routeBits x.1.2).2.2.1,(routeBits x.1.2).2.2.2,
      rankEquiv.symm (Paths.splitRanks x.2).2) := rfl
theorem pack_owner (k : Fin 3) (x : Ticket) : (pack k x).1.val / 2^17 = (owner k x).val := by
  rw [pack_fst]
  change ((routeBits x.1.2).1.val + 2^17 * (rootBits k x.1.1).1.val)/2^17 = _
  rw [Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt (routeBits x.1.2).1.isLt,zero_add]
  rfl
#print axioms pack
end
end Short2755.Primary.RootGame.Alias29.Event

-- rss41004
