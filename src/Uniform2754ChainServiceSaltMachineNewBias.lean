import Uniform2753TopTransfer
namespace Uniform2753.Service.Fee.Couple
open Finset BigOperators ShrincsGolfCandidate.Match Alias29.Shortage
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000

def code56 (v : Ans) : Fin 56 :=
  ⟨(merkleNodeOf v).toNat % 56,Nat.mod_lt _ (by decide)⟩

theorem code56_val (v : Ans) :
    (code56 v).val = (Uniform2753.Top.label 6 (merkleNodeOf v)).val := rfl

theorem code56_eq (x y : Ans) :
    code56 x = code56 y ↔ Uniform2753.Top.label 6 (merkleNodeOf x) =
      Uniform2753.Top.label 6 (merkleNodeOf y) := by
  rw [Fin.ext_iff,Fin.ext_iff,code56_val,code56_val]

/-- Condition on the whole word above bit 119. This preserves the low
    120 uniform bits even though the 131-way high limb is not uniform. -/
def B := 2^136 * (2^120/56+1 : ℕ)

private theorem countBox {T : Type} (V : Finset T) (w : T → ℕ × ℕ) (x y : ℕ)
    (lo : ∀ v, (w v).1 < x) (hi : ∀ v, (w v).2 < y)
    (inject : Set.InjOn w V) : V.card ≤ x * y := by
  have b : V.card ≤ #(range x ×ˢ range y) :=
    card_le_card_of_injOn w (fun a _ =>
      mem_product.mpr ⟨mem_range.mpr (lo a),mem_range.mpr (hi a)⟩) inject
  simpa only [card_product,card_range] using b

theorem upper (r : Fin 56) : #{v | code56 v = r} ≤ B := by
  let w := fun v : Ans => (v.toNat/2^120, (v.toNat%2^120)/56)
  refine countBox _ w (2^136) (2^120/56+1) ?_ ?_ ?_
  · intro v
    change v.toNat/2^120 < 2^136
    have := v.isLt
    omega
  · intro v
    change (v.toNat%2^120)/56 < 2^120/56+1
    omega
  · intro x hx y hy same
    have eq := congrArg Fin.val ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
    simp only [code56,toNat_merkle,HI_A] at eq
    obtain ⟨a,c⟩ := Prod.mk.inj same
    change x.toNat/2^120 = y.toNat/2^120 at a
    change (x.toNat%2^120)/56 = (y.toNat%2^120)/56 at c
    have fixed : x.toNat/2^128 = y.toNat/2^128 := by omega
    rw [fixed] at eq
    apply BitVec.eq_of_toNat_eq
    omega

def A := (2^256 : ℕ) - 55*B

theorem lower (r : Fin 56) : A ≤ #{v | code56 v = r} := by
  let c := fun j => #{v | code56 v = j}
  have all : ∑ j, c j = 2^256 := by
    dsimp only [c]
    rw [← card_eq_sum_card_fiberwise (f:=code56) (s:=univ) (t:=univ)
      (fun _ _ => mem_univ _),card_univ,card_ans]
  have le : ∑ j ∈ univ.erase r, c j ≤ 55*B := by
    refine le_trans (sum_le_sum (g:=fun _ => B) (fun j _ => upper j)) ?_
    rw [sum_const,smul_eq_mul,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
  rw [← add_sum_erase _ c (mem_univ r)] at all
  change A ≤ c r
  unfold A
  omega

section
variable {V R J : Type} [Fintype V] [Fintype R] [Fintype J] [DecidableEq R]
  [DecidableEq J] [Nonempty V] [Nonempty R]

theorem under (f : V → R) (q : ℕ) (hq : ∀ r, q ≤ #{v | f v = r})
    (g : R → ℝ) (hg : ∀ r, 0 ≤ g r) :
    ((q:ℝ)*Fintype.card R/Fintype.card V) * (𝔼 r, g r) ≤ (𝔼 v, g (f v)) := by
  have hs : q * ∑ r, g r ≤ ∑ v, g (f v) := by
    rw [← sum_fiberwise (s := univ) (g := f) (f := fun a => g (f a)),mul_sum]
    refine sum_le_sum fun r _ => ?_
    rw [sum_congr rfl (g := fun _ => g r) (fun a ha => by rw [(mem_filter.1 ha).2]),
      sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hq r) (hg r)
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card]
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right hs (Nat.cast_nonneg _))
  have hR : (Fintype.card R:ℝ) ≠ 0 := by positivity
  field_simp

theorem sides (f : V → R) (a b : ℕ) (lo : ∀ r, a ≤ #{v | f v = r})
    (hi : ∀ r, #{v | f v = r} ≤ b) (F : (J → R) → ℝ) (pos : ∀ v, 0 ≤ F v) :
    ((a:ℝ)*Fintype.card R/Fintype.card V)^Fintype.card J * (𝔼 x,F x) ≤
      (𝔼 h : J → V,F (f ∘ h)) ∧
    (𝔼 h : J → V,F (f ∘ h)) ≤
      ((b:ℝ)*Fintype.card R/Fintype.card V)^Fintype.card J * (𝔼 x,F x) := by
  let proj := fun v : J → V => f ∘ v
  have h (r : J → R) : #{v | proj v = r} = ∏ i, #{x | f x = r i} := by
    have e : ({v | proj v = r} : Finset (J → V)) =
        Fintype.piFinset (fun i => {x | f x = r i}) := by
      ext v
      simp [Fintype.mem_piFinset,proj,funext_iff]
    rw [e,Fintype.card_piFinset]
  have hl (r : J → R) : a^Fintype.card J ≤ #{v | proj v = r} := by
    rw [h]
    exact le_trans (le_of_eq (by simp : a ^ Fintype.card J = ∏ _ : J, a))
      (prod_le_prod' (fun i _ => lo (r i)))
  have hr (r : J → R) : #{v | proj v = r} ≤ b^Fintype.card J := by
    rw [h]
    exact (prod_le_prod' (fun i _ => hi (r i))).trans_eq (by simp)
  simpa only [Fintype.card_fun,Nat.cast_pow,div_pow,mul_pow,proj] using
    And.intro (under proj _ hl F pos) (Uniform2753.Residues.distort proj _ hr F pos)

end

theorem inflate (x : ℝ) (hx : 0 ≤ x) (hi : x ≤ 1+1/2^108) (n : ℕ) (hn : n ≤ 1024) :
    x^n ≤ 1+1/2^96 := by
  have e (j : ℕ) (hj : j ≤ n) : x^j * (1-j/(2:ℝ)^108) ≤ 1 := by
    induction j with
    | zero => simp
    | succ j ih =>
      specialize ih (by omega)
      rw [pow_succ,mul_assoc]
      apply le_trans _ ih
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      push_cast
      have hsmall : (j:ℝ)+1 ≤ 1024 := by exact_mod_cast (hj.trans hn)
      have h := mul_le_mul_of_nonneg_right hi (show 0 ≤ 1 - ((j:ℝ)+1)/2^108 by linarith)
      linarith [Nat.cast_nonneg (α:=ℝ) j]
  have hn' : (n:ℝ) ≤ 1024 := by exact_mod_cast hn
  nlinarith [e n le_rfl,show 0 ≤ x^n by positivity]

theorem deflate (x : ℝ) (hx : 1-1/2^108 ≤ x) (n : ℕ) (hn : n ≤ 1024) :
    1-1/2^96 ≤ x^n := by
  have e (j : ℕ) (hj : j ≤ n) : 1-j/(2:ℝ)^108 ≤ x^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      specialize ih (by omega)
      rw [pow_succ x]
      have hsmall : (j:ℝ) ≤ 1024 := by exact_mod_cast (Nat.le_of_succ_le (hj.trans hn))
      have h := mul_le_mul ih hx (by norm_num) (pow_nonneg (by linarith) _)
      push_cast
      linarith [Nat.cast_nonneg (α:=ℝ) j]
  have hn' : (n:ℝ) ≤ 1024 := by exact_mod_cast hn
  linarith [e n le_rfl]

theorem compare56 {J : Type} [Fintype J] [DecidableEq J]
    (n : Fintype.card J ≤ 1024) (F : (J → Fin 56) → ℝ) (pos : ∀ x, 0 ≤ F x) :
    ((1-1/2^96)*(𝔼 x,F x) ≤ 𝔼 h : J → Ans,F (code56 ∘ h)) ∧
    ((𝔼 h : J → Ans,F (code56 ∘ h)) ≤ (1+1/2^96)*(𝔼 x,F x)) := by
  have pair := sides code56 A B lower upper F pos
  rw [Fintype.card_fin,card_ans] at pair
  have nn : 0 ≤ 𝔼 x,F x := expect_nonneg fun x _ => pos x
  exact ⟨le_trans (mul_le_mul_of_nonneg_right
      (deflate _ (by norm_num [A,B]) _ n) nn) pair.1,
    le_trans pair.2 (mul_le_mul_of_nonneg_right
      (inflate _ (by positivity) (by norm_num [B]) _ n) nn)⟩

#print axioms compare56
end
end Uniform2753.Service.Fee.Couple
