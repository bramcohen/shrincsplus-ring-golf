import Uniform2754ChainCompactEndLayout
namespace Uniform2754.ChainCompact.Full.Vector
open Finset _root_.Alias29.Radix
set_option maxHeartbeats 1800000
set_option maxRecDepth 20000
set_option exponentiation.threshold 200000

abbrev base : ℕ := 2^1536
abbrev guard : ℕ := 2^1535
abbrev pack (f : ℕ → ℕ) := encode base 66 f

theorem ext {f g : ℕ → ℕ} (h : ∀ i < 66, f i = g i) : pack f = pack g :=
  sum_congr rfl fun i hi => by rw [h i (mem_range.mp hi)]

theorem plus (f g : ℕ → ℕ) :
    pack f + pack g = pack (fun i => f i + g i) := by
  simp only [pack,encode,add_mul,sum_add_distrib]

theorem times (k : ℕ) (f : ℕ → ℕ) : k * pack f = pack (fun i => k*f i) := by
  simp only [pack,encode,mul_sum,mul_assoc]

theorem minus (f g : ℕ → ℕ) (h : ∀ i < 66, g i ≤ f i) :
    pack f - pack g = pack (fun i => f i - g i) := by
  have v : pack f = pack (fun i => f i - g i) + pack g := by
    rw [plus]
    exact ext fun i hi => (Nat.sub_add_cancel (h i hi)).symm
  rw [v,Nat.add_sub_cancel]

theorem head (n : ℕ) (f : ℕ → ℕ) :
    encode base (n+1) f = f 0 + base * encode base n (fun i => f (i+1)) := by
  unfold encode
  rw [sum_range_succ',add_comm,mul_sum,pow_zero,mul_one]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [pow_succ]
  ring

theorem zip (n : ℕ) (f g : ℕ → ℕ) (hf : ∀ i < n, f i < base) (hg : ∀ i < n, g i < base) :
    encode base n f &&& encode base n g = encode base n (fun i => f i &&& g i) := by
  induction n generalizing f g with
  | zero => simp [encode]
  | succ n ih =>
    have p : 0 < base := by decide
    have hf' := hf 0 (by omega)
    have hg' := hg 0 (by omega)
    rw [head,head,head,←Nat.mod_add_div (_ &&& _) base,Nat.and_div_two_pow,Nat.and_mod_two_pow,
      Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hf',Nat.mod_eq_of_lt hg',
      Nat.add_mul_div_left _ _ p,Nat.add_mul_div_left _ _ p,Nat.div_eq_of_lt hf',Nat.div_eq_of_lt hg',
      zero_add,zero_add,ih _ _ (fun i hi => hf _ (by omega)) (fun i hi => hg _ (by omega))]

def mask (x y : ℕ) :=
  let top := End.assemble 1536 (fun _ => guard) 66
  (((x+top-y) &&& top) / guard) * (base-1)

def vmax (x y : ℕ) :=
  let m := mask x y
  y + (x &&& m) - (y &&& m)

theorem highbit (a : ℕ) (ha : a < base) :
    a &&& guard = guard * (if guard ≤ a then 1 else 0) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and,Nat.testBit_two_pow]
  split
  · rename_i h
    rw [mul_one,Nat.testBit_two_pow]
    by_cases e : 1535=i
    · subst i
      rw [Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt h ha]
      simp
    simp [e]
  · rename_i h
    by_cases e : 1535=i
    · subst i
      rw [Nat.testBit_lt_two_pow (lt_of_not_ge h)]
      simp
    simp [e]

theorem mask_eq (f g : ℕ → ℕ) (hf : ∀ i < 66, f i < guard) (hg : ∀ i < 66, g i < guard) :
    mask (pack f) (pack g) = pack (fun i => if g i ≤ f i then base-1 else 0) := by
  have b : base = guard + guard := by decide
  have small (i : ℕ) (hi : i < 66) : f i + guard - g i < base := by
    have := hf i hi
    omega
  have le (i : ℕ) (hi : i < 66) : g i ≤ f i+guard := by
    have := hg i hi
    omega
  have h : encode base 66 (fun i => (f i + guard - g i) &&& guard) =
      guard * pack (fun i => if g i ≤ f i then 1 else 0) := by
    rw [times]
    apply ext
    intro i hi
    rw [highbit _ (small i hi)]
    have p : 0 < guard := by decide
    split_ifs <;> first | rfl | omega
  unfold mask
  rw [End.assemble_eq]
  change ((pack f + pack (fun _ => guard) - pack g) &&& pack (fun _ => guard)) /
    guard * (base-1) = _
  rw [plus,minus _ _ le,zip _ _ _ small (by intros;exact (by decide : guard < base))]
  rw [h,
    Nat.mul_div_cancel_left _ (by decide : 0 < guard),mul_comm,times]
  apply ext
  intro i _
  split <;> simp

theorem vmax_eq (f g : ℕ → ℕ) (hf : ∀ i < 66, f i < guard) (hg : ∀ i < 66, g i < guard) :
    vmax (pack f) (pack g) = pack (fun i => max (f i) (g i)) := by
  have small (i : ℕ) (hi : i < 66) : (if g i ≤ f i then base-1 else 0) < base := by
    split <;> decide
  have hf' (i : ℕ) (hi : i<66) := lt_trans (hf i hi) (by decide : guard < base)
  have hg' (i : ℕ) (hi : i<66) := lt_trans (hg i hi) (by decide : guard < base)
  unfold vmax
  rw [mask_eq _ _ hf hg]
  dsimp only
  rw [zip _ _ _ hf' small,zip _ _ _ hg' small,plus,minus]
  · apply ext
    intro i hi
    split
    · rename_i h
      rw [Nat.and_two_pow_sub_one_of_lt_two_pow (hf' i hi),
        Nat.and_two_pow_sub_one_of_lt_two_pow (hg' i hi),max_eq_left h]
      omega
    · rename_i h
      simp [max_eq_right (le_of_not_ge h)]
  · intro i hi
    exact le_trans Nat.and_le_left (Nat.le_add_right _ _)

#print axioms vmax_eq
end Uniform2754.ChainCompact.Full.Vector
