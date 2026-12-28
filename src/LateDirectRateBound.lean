import Uniform2754LateProductRateBand

/-! A fixed 544-bit radix for all blocks, including blocks 8–10.
Keep the population of each band instead of bounding both populations by
28. Sum the four reservation factors over the actual demand bits. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank
open Contacts Paths Finset
open Forest.Single.Prefix Mixed.Kernel
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

namespace DirectBand

def weight (n : ℕ) (p : Bool) := if p then (5*n^2+7)/8 else 2
def toll (n : ℕ) (p : Bool) := if p then (5*n^2+7)/8 else 4
def both (n : ℕ) := toll n true + toll n false

theorem slot {b p : ℕ} (r : radix b ≤ 2025) (hp : p ≤ 64*2025)
    (n : ℕ) (m x : Bool) :
    n^(if m then 2 else 0) * reserve m x b p ≤
      weight n m * 259200^(if m then 2 else 0) := by
  cases m
  · simp [reserve,weight]
  cases x
  · change n^2 * (128*radix b*(16*radix b+p)) ≤ ((5*n^2+7)/8) * 259200^2
    refine (Nat.mul_le_mul_left (n^2) (Nat.mul_le_mul (Nat.mul_le_mul_left 128 r)
      (Nat.add_le_add (Nat.mul_le_mul_left 16 r) hp))).trans ?_
    omega
  · simp [reserve]

theorem band {b n a c : ℕ} (r : radix b ≤ 2025)
    (ha : a ≤ 64*2025) (hc : c ≤ 64*2025) (p q x y : Bool) :
    let h := (if p then 2 else 0) + (if q then 2 else 0)
    n.descFactorial h * (factorAt x a + factorAt y c)^(n-h) *
      (reserve p x b a * reserve q y b c) ≤ weight n p * weight n q * 259200^n := by
  intro h
  by_cases le : h ≤ n
  · have slots : n^h * (reserve p x b a * reserve q y b c) ≤
        weight n p * weight n q * 259200^h := by
      unfold h
      rw [pow_add,pow_add]
      convert Nat.mul_le_mul (slot r ha n p x) (slot r hc n q y) using 1 <;> ac_rfl
    have f : factorAt x a + factorAt y c ≤ 259200 := by
      unfold factorAt
      split_ifs <;> omega
    calc
      _ = (n.descFactorial h * (reserve p x b a * reserve q y b c)) *
          (factorAt x a + factorAt y c)^(n-h) := by ac_rfl
      _ ≤ weight n p * weight n q * 259200^h * 259200^(n-h) := Nat.mul_le_mul
        ((Nat.mul_le_mul_right _ (Nat.descFactorial_le_pow n h)).trans slots) (Nat.pow_le_pow_left f _)
      _ = _ := by rw [mul_assoc,← pow_add,Nat.add_sub_of_le le]
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (not_le.mp le),zero_mul,zero_mul]
    exact Nat.zero_le _

def bill (f : ℕ → Bool → ℕ) (e l : ℕ) (m : Masks.Mask) :=
  2025 * (f e (m 0) * f e (m 1) * (f l (m 2) * f l (m 3)) * 259200^28)

theorem unrestricted {u b k e l : ℕ} (h : k+e+l ≤ 28) (m : Masks.Mask) :
    _root_.Alias29.PairLite.freeAt u b k (lanes e l) false 1 m ≤ bill weight e l m := by
  have r : radix b ≤ 2025 := by unfold radix; split_ifs <;> omega
  let t := cap b + 1
  have a : offer0 b false 1 t t t t ≤ 64*2025 := by simp [t,offer0,rankBase]; omega
  have c : offer1 b false 1 t t t t ≤ 64*2025 := by simp [t,offer1,rankBase]; omega
  have f : offer2 b false 1 t t t t ≤ 64*2025 := by simp [t,offer2,rankBase]; omega
  have g : offer3 b false 1 t t t t ≤ 64*2025 := by simp [t,offer3,rankBase]; omega
  have z : center b 1 t t t t ≤ 259200 := by simp [t,center,rankBase]; omega
  let x (j : ℕ) := decide (j < starts u b)
  have low := band (n:=e) r a c (m 0) (m 1) (x 0) (x 1)
  have high := band (n:=l) r f g (m 2) (m 3) (x 2) (x 3)
  unfold bill
  change radix b * _root_.Alias29.PairLite.calcTerm u b k (lanes e l) false 1 m t t t t ≤ _
  rw [termLite]
  apply Nat.mul_le_mul r
  have v := Nat.mul_le_mul (Nat.pow_le_pow_left z k) (Nat.mul_le_mul low high)
  let E := weight e (m 0) * weight e (m 1)
  let L := weight l (m 2) * weight l (m 3)
  have last : 259200^k * (E * 259200^e * (L * 259200^l)) ≤ E * L * 259200^28 := by
    calc
      _ = E * L * 259200^(k+e+l) := by rw [pow_add,pow_add]; ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h)
  apply le_trans _ (v.trans last)
  simp only [calcTerm,powerEq,lanes,roleCount,Bool.false_eq_true,if_false,if_true,t,x]
  exact le_of_eq (by ac_rfl)

theorem line {u b k e l : ℕ} (h : k+e+l ≤ 28) (m d : Mask) (t : Fin 3) :
    Mixed.Kernel.lineItem m (natCode u b k (lanes e l) m false d 1)
      (natCode u b k (lanes e l) m true d 1) t ≤ bill toll e l (masksEquiv m) := by
  have p := single_le_sum (f:=fun w => natCode u b k (lanes e l) m false w 1)
    (fun _ _ => Nat.zero_le _) (mem_univ d)
  rw [natTotal,← freeAtEq] at p
  have a := p.trans (unrestricted h (masksEquiv m))
  have y := thinCode u b k (lanes e l) 1 m d
  by_cases hm : m.Nonempty
  · have wt (n : ℕ) (j : Bool) : weight n j ≤ toll n j := by cases j <;> simp [weight,toll]
    have le : bill weight e l (masksEquiv m) ≤ bill toll e l (masksEquiv m) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul
        (Nat.mul_le_mul (wt ..) (wt ..)) (Nat.mul_le_mul (wt ..) (wt ..))))
    unfold Mixed.Kernel.lineItem
    rw [if_pos hm]
    split
    · exact a.trans le
    exact Nat.zero_le _
  have eq := not_nonempty_iff_eq_empty.mp hm
  have le : 4 * bill weight e l (masksEquiv m) ≤ bill toll e l (masksEquiv m) := by
    simp [eq,bill,masksEquiv,toll,weight]
  unfold Mixed.Kernel.lineItem
  rw [if_neg hm]
  split_ifs <;> omega

theorem joint {e l : ℕ} (h : e+l ≤ 28) : both e * both l ≤ 16384 := by
  have table : ∀ j : Fin 29, both j.val * both (28-j.val) ≤ 16384 := by decide +kernel
  have mono : both l ≤ both (28-e) := by
    have h2 := Nat.pow_le_pow_left (show l ≤ 28-e by omega) 2
    simp only [both,toll,if_true,Bool.false_eq_true,if_false]
    omega
  exact (Nat.mul_le_mul_left _ mono).trans (table ⟨e,by omega⟩)

theorem channel_lt {u b k e l : ℕ} (h : k+e+l ≤ 28) (i o : Bool) (t : Fin 3) :
    Mixed.Kernel.channelEval u b k (lanes e l) i o t 1 < 2^544 := by
  let F := fun m d => Mixed.Kernel.lineItem m (natCode u b k (lanes e l) m false d 1)
    (natCode u b k (lanes e l) m true d 1) t
  have one (a c r : Bool) :
      F (fromBits ![i,a,c,r]) (fromBits ![a,c,r,o]) ≤
      2025 * (toll e i * toll e a * (toll l c * toll l r) * 259200^28) := by
    have p := line (u:=u) (b:=b) h (fromBits ![i,a,c,r]) (fromBits ![a,c,r,o]) t
    simp only [fromBits,Equiv.apply_symm_apply] at p
    exact p
  change (∑ w : Mask, if pending w=o then F (needMask i w) w else 0) < _
  rw [splitPending]
  unfold trio
  refine lt_of_le_of_lt (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add (one true true true) (one true true false))
      (Nat.add_le_add (one true false true) (one true false false)))
    (Nat.add_le_add (Nat.add_le_add (one false true true) (one false true false))
      (Nat.add_le_add (one false false true) (one false false false)))) ?_
  have hi : toll e i ≤ both e := by cases i <;> unfold both <;> omega
  calc
    _ = 2025 * ((toll e i * both l) * (both e * both l) * 259200^28) := by unfold both; ring
    _ ≤ 2025 * (16384 * 16384 * 259200^28) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul
        ((Nat.mul_le_mul_right _ hi).trans (joint (by omega))) (joint (by omega))))
    _ < _ := by decide +kernel

end DirectBand
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank
