import Uniform2754IncompleteD1LaneSum
import Uniform2754IncompleteSideDigitVec
import Alias29Alphabet
namespace Uniform2754.SideEval.Wide.RankColumn
section
open Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
set_option Elab.async false

def pop (n x : ℕ) := digit 16 (n-1) (x * ones 16 n)

theorem popEq {n : ℕ} (pos : 0 < n) (small : n < 2^16) (f : ℕ → ℕ)
    (bits : ∀ i < n, f i ≤ 1) : pop n (vec 16 n f) = ∑ i ∈ range n, f i := by
  let v := fun i => ones 16 n <<< (i*16)
  have high (j : ℕ) : digit 16 j (ones 16 n) ≤ 1 := by
    rw [onesEq _ _ (by decide)]
    by_cases h : j < n
    · rw [digitVec (by intros; decide) h]
    · rw [digitHigh (vecBound (by intros; decide)) (by omega)]
      decide
  have bound (j i : ℕ) : digit 16 j (v i) ≤ 1 := by
    unfold v
    rw [shiftDigit]
    split
    · exact high _
    · decide
  have room (j : ℕ) : ∑ i ∈ range n, f i * digit 16 j (v i) < 2^16 := by
    refine lt_of_le_of_lt (sum_le_card_nsmul _ _ 1 ?_) ?_
    · intro i hi
      exact (Nat.mul_le_mul (bits _ (mem_range.mp hi)) (bound _ _)).trans (by decide)
    · simpa using small
  have e : vec 16 n f * ones 16 n = ∑ i ∈ range n, f i * v i := by
    rw [vec,_root_.Alias29.Radix.encode,sum_mul]
    apply sum_congr rfl
    intro i _
    unfold v
    rw [Nat.shiftLeft_eq,Nat.mul_comm i 16,pow_mul]
    ac_rfl
  rw [pop,e,weightedLaneSum _ f v _ room]
  apply sum_congr rfl
  intro i hi
  have le := mem_range.mp hi
  unfold v
  rw [shiftDigit,if_pos (by omega : i ≤ n-1),onesEq _ _ (by decide),
    digitVec (by intros; decide) (by omega : n-1-i < n),mul_one]
end
section
open Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
set_option Elab.async false

def extractLow (n k z : ℕ) :=
  z % 2^(n*16) &&& ((2^k-1) * ones 16 n)

theorem extractLowEq (n k z : ℕ) (hk : k ≤ 16) :
    extractLow n k z = vec 16 n (fun i => digit 16 i z % 2^k) := by
  have small (i) (_ : i < n) : digit 16 i z < 2^16 := Nat.mod_lt _ (by decide)
  have lim (i) (_ : i < n) : 2^k-1 < (2:ℕ)^16 := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hk
    omega
  rw [extractLow,←vecDigit,onesEq _ _ (by decide),times]
  simp only [mul_one]
  rw [band small lim]
  exact same fun _ _ => Nat.and_two_pow_sub_one_eq_mod _ _

theorem field (a i t : ℕ) (ht : t < 4) :
    digit 16 i (a >>> (4*t)) % 2^4 =
      _root_.Alias29.Alphabet.digit (_root_.Alias29.Alphabet.word a i) t := by
  have e : 65536 = (16:ℕ)^t * 16^(4-t) := by rw [←pow_add,Nat.add_sub_of_le ht.le]; decide
  have d : (16:ℕ) ∣ 16^(4-t) := dvd_pow_self _ (by omega)
  delta _root_.Alias29.Alphabet.digit _root_.Alias29.Alphabet.word
  rw [digit,Nat.mod_mod_of_dvd _ (by decide : (2:ℕ)^4 ∣ 2^16),
    Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul,Nat.mul_comm (2^(4*t)),
    e,
    Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd _ d,Nat.div_div_eq_div_mul,
    Nat.mul_comm 16 i,pow_mul (2:ℕ) 4 t]
  rfl

def column (n t a : ℕ) := extractLow n 4 (a >>> (4*t))

theorem columnEq (n t a : ℕ) (ht : t < 4) :
    column n t a = vec 16 n (fun i =>
      _root_.Alias29.Alphabet.digit (_root_.Alias29.Alphabet.word a i) t) := by
  rw [column,extractLowEq _ _ _ (by decide)]
  exact same fun i _ => field a i t ht
end
section
open Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
set_option Elab.async false

open _root_.Alias29.Alphabet (word)
abbrev fieldAt (a i t : ℕ) := _root_.Alias29.Alphabet.digit (word a i) t

def less (n t a d : ℕ) :=
  ones 16 n - column n 1 (column n t a + (16-d) * ones 16 n)

theorem wordAt (n i : ℕ) (f : ℕ → ℕ) (hi : i < n) (small : ∀ j < n, f j < 2^16) :
    word (vec 16 n f) i = f i := by
  delta word
  rw [Nat.mul_comm 16 i]
  exact digitVec small hi

theorem lessEq (n t a d : ℕ) (ht : t < 4) (hd : d < 16) :
    less n t a d = vec 16 n (fun i => if fieldAt a i t < d then 1 else 0) := by
  let f := fun i => fieldAt a i t + (16-d)
  have small (i : ℕ) : fieldAt a i t < 16 := Nat.mod_lt _ (by decide)
  have cap (i : ℕ) (_ : i < n) : f i < 2^16 := by
    have := small i
    unfold f
    omega
  have e : column n t a + (16-d)*ones 16 n = vec 16 n f := by
    rw [columnEq _ _ _ ht,onesEq _ _ (by decide),times,plus]
    simp only [mul_one,f,fieldAt]
  have hi : column n 1 (vec 16 n f) =
      vec 16 n (fun i => if fieldAt a i t < d then 0 else 1) := by
    rw [columnEq _ _ _ (by decide)]
    apply same
    intro i hit
    rw [wordAt n i f hit cap]
    delta _root_.Alias29.Alphabet.digit
    rw [pow_one]
    have := small i
    unfold f
    split <;> omega
  rw [less,e,hi,onesEq _ _ (by decide)]
  rw [minus (by intro i _; split <;> decide)]
  apply same
  intro i _
  split <;> rfl
end
section
open Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
set_option Elab.async false

open _root_.Alias29.Alphabet (word)

def select (n a z mask t : ℕ) :=
  if mask.testBit t then less n t a (_root_.Alias29.Alphabet.digit z t) else ones 16 n

def acceptsAt (z mask t y : ℕ) :=
  !mask.testBit t || _root_.Alias29.Alphabet.digit y t < _root_.Alias29.Alphabet.digit z t

def keep (n a z mask : ℕ) : List ℕ → ℕ
  | [] => ones 16 n
  | t::ts => select n a z mask t &&& keep n a z mask ts

theorem selectEq (n a z mask t : ℕ) (ht : t < 4) :
    select n a z mask t =
      vec 16 n (fun i => (acceptsAt z mask t (word a i)).toNat) := by
  rw [select]
  split
  · rename_i e
    rw [lessEq n t a (_root_.Alias29.Alphabet.digit z t) ht (Nat.mod_lt _ (by decide))]
    apply same
    intro i _
    simp only [acceptsAt,e,Bool.not_true,Bool.false_or,fieldAt]
    split
    · rename_i lt
      rw [decide_eq_true lt]
      rfl
    · rename_i ge
      rw [decide_eq_false ge]
      rfl
  · rename_i e
    rw [onesEq _ _ (by decide)]
    simp [acceptsAt,Bool.eq_false_iff.mpr e]

theorem keepEq (n a z mask : ℕ) (ts : List ℕ) (ht : ∀ t ∈ ts, t < 4) :
    keep n a z mask ts =
      vec 16 n (fun i => (ts.all fun t => acceptsAt z mask t (word a i)).toNat) := by
  have bit (x : Bool) : x.toNat < 2^16 := by cases x <;> decide
  induction ts with
  | nil => rw [keep,onesEq _ _ (by decide)]; rfl
  | cons t ts ih =>
    rw [keep,selectEq _ _ _ _ _ (ht _ (by simp)),ih (fun j hj => ht j (by simp [hj])),
      band (fun _ _ => bit _) (fun _ _ => bit _)]
    apply same
    intro i _
    rw [List.all_cons]
    cases acceptsAt z mask t (word a i) <;>
      cases ts.all (fun j => acceptsAt z mask j (word a i)) <;> rfl
end
end Uniform2754.SideEval.Wide.RankColumn
