import Alias29Scan
import Uniform2752TopScan

/-! Adaptation of the 2,753 `SaltMachineNewBias` (`code56`, fibre counts, `compare56`) to the
2,752 setup.  DRAFT, not compiled (no toolchain).

* `Ans`, `merkleNodeOf`, `toNat_merkle`, `HI_A`, `card_ans` are the `Alias29.Shortage` ones of
  `Alias29Scan` (shared by 2,752 and 2,753).  There is no `Uniform2753.Top.label` on main, so the
  residue is `code m` for an arbitrary modulus `m` (instance `NeZero m`); `code_residue` ties it
  to `Uniform2752.Top.residue`.
* The numerals 56, 55 = 56 - 1, 136, 120 of the source are now: the modulus `m`, `m - 1`,
  `256 - 120`, and the low width `120` of `merkleNodeOf` (unchanged, it is that function's width).
  The 2,752 modulus is `(Uniform2752.Top.row 8).modulus`, proved to be 56 (`row8_modulus`).
* `1024` and `2^96`, `2^108` of the source become `k = card J` and `eps m k = 2 k m^2 / 2^120`;
  `compare56` recovers the old statement (`k <= 1024`, `1 ± 1/2^96`).
  At 2,752 the join of modulus 56 has child width `263` (`row8_child`), so `k = 2*263 <= 1024`. -/
namespace Uniform2752.Salt
open Finset BigOperators Alias29.Shortage
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000

theorem row8_modulus : (Uniform2752.Top.row 8).modulus = 56 := by decide
theorem row8_child : (Uniform2752.Top.row 8).child = 263 := by decide

instance instNeZero56 : NeZero (56 : ℕ) := ⟨by norm_num⟩

/-- Residue of the merkle node of an answer. -/
def code (m : ℕ) [NeZero m] (v : Ans) : Fin m :=
  ⟨(merkleNodeOf v).toNat % m, Nat.mod_lt _ (Nat.pos_of_neZero m)⟩

theorem code_val (m : ℕ) [NeZero m] (v : Ans) :
    (code m v).val = (merkleNodeOf v).toNat % m := rfl

/-- `code m` is `Uniform2752.Top.residue` on the node, read as an element of `Fin N`. -/
theorem code_residue (m : ℕ) [NeZero m] (N : ℕ) (v : Ans) (hv : (merkleNodeOf v).toNat < N) :
    Uniform2752.Top.residue (Nat.pos_of_neZero m) (⟨(merkleNodeOf v).toNat, hv⟩ : Fin N) =
      code m v :=
  Fin.ext rfl

/-- Condition on the whole word above bit 119: the fibre bound. -/
def fibreMax (m : ℕ) : ℕ := 2^136 * (2^120/m + 1)

private theorem countBox {T : Type} (V : Finset T) (w : T → ℕ × ℕ) (x y : ℕ)
    (lo : ∀ v, (w v).1 < x) (hi : ∀ v, (w v).2 < y)
    (inject : Set.InjOn w V) : V.card ≤ x * y := by
  have b : V.card ≤ #(range x ×ˢ range y) :=
    card_le_card_of_injOn w (fun a _ =>
      mem_product.mpr ⟨mem_range.mpr (lo a), mem_range.mpr (hi a)⟩) inject
  simpa only [card_product, card_range] using b

theorem upper (m : ℕ) [NeZero m] (r : Fin m) : #{v : Ans | code m v = r} ≤ fibreMax m := by
  let w := fun v : Ans => (v.toNat/2^120, (v.toNat%2^120)/m)
  refine countBox _ w (2^136) (2^120/m+1) ?_ ?_ ?_
  · intro v
    change v.toNat/2^120 < 2^136
    have := v.isLt
    omega
  · intro v
    change (v.toNat%2^120)/m < 2^120/m+1
    exact Nat.lt_succ_of_le
      (Nat.div_le_div_right (Nat.mod_lt _ (by norm_num : 0 < 2^120)).le)
  · intro x hx y hy same
    have eq := congrArg Fin.val ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
    simp only [code, toNat_merkle, HI_A] at eq
    obtain ⟨a, c⟩ := Prod.mk.inj same
    change x.toNat/2^120 = y.toNat/2^120 at a
    change (x.toNat%2^120)/m = (y.toNat%2^120)/m at c
    have fixed : x.toNat/2^128 = y.toNat/2^128 := by omega
    rw [fixed] at eq
    have hmod : x.toNat % 2^120 % m = y.toNat % 2^120 % m :=
      Nat.ModEq.add_right_cancel' _ eq
    have low : x.toNat % 2^120 = y.toNat % 2^120 :=
      calc x.toNat % 2^120 = x.toNat % 2^120 % m + m * (x.toNat % 2^120 / m) :=
            (Nat.mod_add_div _ _).symm
        _ = y.toNat % 2^120 % m + m * (y.toNat % 2^120 / m) := by rw [hmod, c]
        _ = y.toNat % 2^120 := Nat.mod_add_div _ _
    apply BitVec.eq_of_toNat_eq
    omega

section
variable {V R J : Type} [Fintype V] [Fintype R] [Fintype J] [DecidableEq R]
  [DecidableEq J] [Nonempty V] [Nonempty R]

theorem under (f : V → R) (q : ℕ) (hq : ∀ r, q ≤ #{v | f v = r})
    (g : R → ℝ) (hg : ∀ r, 0 ≤ g r) :
    ((q:ℝ)*Fintype.card R/Fintype.card V) * (𝔼 r, g r) ≤ (𝔼 v, g (f v)) := by
  have hs : q * ∑ r, g r ≤ ∑ v, g (f v) := by
    rw [← sum_fiberwise (s := univ) (g := f) (f := fun a => g (f a)), mul_sum]
    refine sum_le_sum fun r _ => ?_
    rw [sum_congr rfl (g := fun _ => g r) (fun a ha => by rw [(mem_filter.1 ha).2]),
      sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hq r) (hg r)
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card]
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right hs (Nat.cast_nonneg _))
  have hR : (Fintype.card R:ℝ) ≠ 0 := by positivity
  field_simp

/-- The upper side; this is `Uniform2753.Residues.distort`, which is not on main. -/
theorem upper_over (f : V → R) (b : ℕ) (hb : ∀ r, #{v | f v = r} ≤ b)
    (g : R → ℝ) (hg : ∀ r, 0 ≤ g r) :
    (𝔼 v, g (f v)) ≤ ((b:ℝ)*Fintype.card R/Fintype.card V) * (𝔼 r, g r) := by
  have hs : ∑ v, g (f v) ≤ b * ∑ r, g r := by
    rw [← sum_fiberwise (s := univ) (g := f) (f := fun a => g (f a)), mul_sum]
    refine sum_le_sum fun r _ => ?_
    rw [sum_congr rfl (g := fun _ => g r) (fun a ha => by rw [(mem_filter.1 ha).2]),
      sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hb r) (hg r)
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card]
  refine le_trans (div_le_div_of_nonneg_right hs (Nat.cast_nonneg _)) (le_of_eq ?_)
  have hR : (Fintype.card R:ℝ) ≠ 0 := by positivity
  field_simp

theorem lower_of_upper (f : V → R) (B : ℕ) (up : ∀ r, #{v | f v = r} ≤ B) (r : R) :
    Fintype.card V - (Fintype.card R - 1) * B ≤ #{v | f v = r} := by
  let c := fun j => #{v | f v = j}
  have all : ∑ j, c j = Fintype.card V := by
    dsimp only [c]
    rw [← card_eq_sum_card_fiberwise (f := f) (s := univ) (t := univ)
      (fun _ _ => mem_univ _), card_univ]
  have le : ∑ j ∈ univ.erase r, c j ≤ (Fintype.card R - 1) * B := by
    refine le_trans (sum_le_sum (g := fun _ => B) (fun j _ => up j)) ?_
    rw [sum_const, smul_eq_mul, card_erase_of_mem (mem_univ _), card_univ]
  rw [← add_sum_erase _ c (mem_univ r)] at all
  change _ ≤ c r
  omega

theorem sides (f : V → R) (a b : ℕ) (lo : ∀ r, a ≤ #{v | f v = r})
    (hi : ∀ r, #{v | f v = r} ≤ b) (F : (J → R) → ℝ) (pos : ∀ v, 0 ≤ F v) :
    ((a:ℝ)*Fintype.card R/Fintype.card V)^Fintype.card J * (𝔼 x, F x) ≤
      (𝔼 h : J → V, F (f ∘ h)) ∧
    (𝔼 h : J → V, F (f ∘ h)) ≤
      ((b:ℝ)*Fintype.card R/Fintype.card V)^Fintype.card J * (𝔼 x, F x) := by
  let proj := fun v : J → V => f ∘ v
  have h (r : J → R) : #{v | proj v = r} = ∏ i, #{x | f x = r i} := by
    have e : ({v | proj v = r} : Finset (J → V)) =
        Fintype.piFinset (fun i => {x | f x = r i}) := by
      ext v
      simp [Fintype.mem_piFinset, proj, funext_iff]
    rw [e, Fintype.card_piFinset]
  have hl (r : J → R) : a^Fintype.card J ≤ #{v | proj v = r} := by
    rw [h]
    exact le_trans (le_of_eq (by simp : a ^ Fintype.card J = ∏ _ : J, a))
      (prod_le_prod' (fun i _ => lo (r i)))
  have hr (r : J → R) : #{v | proj v = r} ≤ b^Fintype.card J := by
    rw [h]
    exact (prod_le_prod' (fun i _ => hi (r i))).trans_eq (by simp)
  simpa only [Fintype.card_fun, Nat.cast_pow, div_pow, mul_pow, proj] using
    And.intro (under proj _ hl F pos) (upper_over proj _ hr F pos)
end

/-- Lower fibre bound. -/
def fibreMin (m : ℕ) : ℕ := 2^256 - (m-1) * fibreMax m

theorem lower (m : ℕ) [NeZero m] (r : Fin m) : fibreMin m ≤ #{v : Ans | code m v = r} := by
  have h := lower_of_upper (code m) (fibreMax m) (upper m) r
  rw [card_ans, Fintype.card_fin] at h
  exact h

/-- Relative window of a fibre: `delta m = m^2 / 2^120`. -/
def delta (m : ℕ) : ℝ := (m:ℝ) * m / 2^120

/-- The comparison error for tuples of length `k`. -/
def eps (m k : ℕ) : ℝ := 2 * (k:ℝ) * delta m

theorem delta_nonneg (m : ℕ) : 0 ≤ delta m := by unfold delta; positivity

theorem delta_scale (m : ℕ) : delta m * 2^256 = (m:ℝ) * m * 2^136 := by
  unfold delta
  rw [div_mul_eq_mul_div, div_eq_iff (by positivity)]
  ring

theorem fibreMax_mul_le (m : ℕ) [NeZero m] :
    (fibreMax m : ℝ) * m ≤ 2^256 + 2^136 * m := by
  have hq : 2^120 / m * m ≤ 2^120 := Nat.div_mul_le_self _ _
  have hBm : fibreMax m * m ≤ 2^256 + 2^136 * m :=
    calc fibreMax m * m = 2^136 * (2^120 / m * m + m) := by unfold fibreMax; ring
      _ ≤ 2^136 * (2^120 + m) := Nat.mul_le_mul_left _ (Nat.add_le_add_right hq m)
      _ = 2^256 + 2^136 * m := by ring
  exact_mod_cast hBm

theorem window_hi (m : ℕ) [NeZero m] : (fibreMax m : ℝ) * m / 2^256 ≤ 1 + delta m := by
  have hr := fibreMax_mul_le m
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast Nat.pos_of_neZero m
  have h2 : (m:ℝ) * 1 ≤ m * m := mul_le_mul_of_nonneg_left hm1 (by positivity)
  have e := delta_scale m
  rw [div_le_iff₀ (by positivity)]
  nlinarith [e, hr, h2]

theorem window_lo (m : ℕ) [NeZero m] : 1 - delta m ≤ (fibreMin m : ℝ) * m / 2^256 := by
  have hm1n : 1 ≤ m := Nat.pos_of_neZero m
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm1n
  have hm0 : (0:ℝ) ≤ m := by positivity
  have hr := fibreMax_mul_le m
  have h1 : 2^256 ≤ fibreMin m + (m-1) * fibreMax m := by
    unfold fibreMin; exact le_tsub_add
  have h1r : (2:ℝ)^256 ≤ (fibreMin m : ℝ) + ((m:ℝ) - 1) * fibreMax m := by
    have := (Nat.cast_le (α := ℝ)).mpr h1
    push_cast [Nat.cast_sub hm1n] at this
    linarith
  have e := delta_scale m
  rw [le_div_iff₀ (by positivity)]
  have s1 : ((2:ℝ)^256 - ((m:ℝ)-1) * fibreMax m) * m ≤ (fibreMin m : ℝ) * m :=
    mul_le_mul_of_nonneg_right (by linarith) hm0
  have s2 : ((m:ℝ)-1) * ((fibreMax m : ℝ) * m) ≤ ((m:ℝ)-1) * (2^256 + 2^136 * m) :=
    mul_le_mul_of_nonneg_left hr (by linarith)
  nlinarith [e, s1, s2, hm0]

/-- Abstract `inflate`: `delta` replaces `1/2^108`, `n * delta <= 1` replaces `n <= 1024`. -/
theorem inflate_aux (δ x : ℝ) (hδ : 0 ≤ δ) (hx : 0 ≤ x) (hi : x ≤ 1+δ) (n : ℕ)
    (hn : (n:ℝ)*δ ≤ 1) (j : ℕ) (hj : j ≤ n) : x^j * (1-j*δ) ≤ 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    have ih' := ih (Nat.le_of_succ_le hj)
    have hjn : ((j:ℝ)+1) ≤ n := by exact_mod_cast hj
    have hjd : ((j:ℝ)+1)*δ ≤ 1 := le_trans (mul_le_mul_of_nonneg_right hjn hδ) hn
    have hsmall : 0 ≤ 1 - ((j:ℝ)+1)*δ := by linarith
    have stp : x * (1 - ((j:ℝ)+1)*δ) ≤ 1 - j*δ := by
      have h := mul_le_mul_of_nonneg_right hi hsmall
      have h2 : 0 ≤ ((j:ℝ)+1)*(δ*δ) := by positivity
      nlinarith [h, h2]
    calc x^(j+1) * (1 - ((j+1:ℕ):ℝ)*δ) = x^j * (x * (1 - ((j:ℝ)+1)*δ)) := by
          push_cast; ring
      _ ≤ x^j * (1 - j*δ) := mul_le_mul_of_nonneg_left stp (pow_nonneg hx j)
      _ ≤ 1 := ih'

theorem deflate_aux (δ x : ℝ) (hδ : 0 ≤ δ) (hx : 1-δ ≤ x) (n : ℕ)
    (hn : (n:ℝ)*δ ≤ 1) (j : ℕ) (hj : j ≤ n) : 1-j*δ ≤ x^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have ih' := ih (Nat.le_of_succ_le hj)
    have hjn : ((j:ℝ)+1) ≤ n := by exact_mod_cast hj
    have hjd : ((j:ℝ)+1)*δ ≤ 1 := le_trans (mul_le_mul_of_nonneg_right hjn hδ) hn
    have hj0 : 0 ≤ (j:ℝ)*δ := mul_nonneg (Nat.cast_nonneg j) hδ
    have hx0 : 0 ≤ x := by linarith
    calc 1 - ((j+1:ℕ):ℝ)*δ ≤ (1-j*δ)*(1-δ) := by
          push_cast; nlinarith [mul_nonneg hj0 hδ]
      _ ≤ x^j * x := mul_le_mul ih' hx (by linarith) (pow_nonneg hx0 j)
      _ = x^(j+1) := by ring

theorem pow_hi (δ x : ℝ) (hδ : 0 ≤ δ) (hx : 0 ≤ x) (hi : x ≤ 1+δ) (k : ℕ)
    (hk : 2*(k:ℝ)*δ ≤ 1) : x^k ≤ 1 + 2*k*δ := by
  have t0 : 0 ≤ (k:ℝ)*δ := mul_nonneg (Nat.cast_nonneg k) hδ
  have e := inflate_aux δ x hδ hx hi k (by linarith) k le_rfl
  by_contra h
  push_neg at h
  have pos : 0 < 1 - (k:ℝ)*δ := by linarith
  have h3 := mul_lt_mul_of_pos_right h pos
  nlinarith [mul_nonneg t0 (show 0 ≤ 1 - 2*((k:ℝ)*δ) by linarith)]

theorem pow_lo (δ x : ℝ) (hδ : 0 ≤ δ) (hx : 1-δ ≤ x) (k : ℕ)
    (hk : 2*(k:ℝ)*δ ≤ 1) : 1 - 2*k*δ ≤ x^k := by
  have t0 : 0 ≤ (k:ℝ)*δ := mul_nonneg (Nat.cast_nonneg k) hδ
  have e := deflate_aux δ x hδ hx k (by linarith) k le_rfl
  linarith

/-- The 2,752 `compare`: tuples of residues of answers against uniform residue tuples.
`small` replaces `card J <= 1024`. -/
theorem compare (m : ℕ) [NeZero m] {J : Type} [Fintype J] [DecidableEq J]
    (small : 2 * Fintype.card J * (m*m) ≤ 2^120)
    (F : (J → Fin m) → ℝ) (pos : ∀ x, 0 ≤ F x) :
    ((1 - eps m (Fintype.card J)) * (𝔼 x, F x) ≤ 𝔼 h : J → Ans, F (code m ∘ h)) ∧
    ((𝔼 h : J → Ans, F (code m ∘ h)) ≤ (1 + eps m (Fintype.card J)) * (𝔼 x, F x)) := by
  have pair := sides (J := J) (code m) (fibreMin m) (fibreMax m) (lower m) (upper m) F pos
  rw [Fintype.card_fin, card_ans] at pair
  have hc : (((2^256 : ℕ)) : ℝ) = (2:ℝ)^256 := by norm_num
  rw [hc] at pair
  have hδ := delta_nonneg m
  have hk : 2 * (Fintype.card J : ℝ) * delta m ≤ 1 := by
    have h2 : (2:ℝ) * (Fintype.card J : ℝ) * ((m:ℝ) * m) ≤ 2^120 := by exact_mod_cast small
    unfold delta
    rw [mul_div_assoc', div_le_one (by positivity)]
    exact h2
  have nn : 0 ≤ 𝔼 x, F x := Finset.expect_nonneg fun x _ => pos x
  have lo' := pow_lo (delta m) _ hδ (window_lo m) (Fintype.card J) hk
  have hi' := pow_hi (delta m) _ hδ (by positivity) (window_hi m) (Fintype.card J) hk
  exact ⟨le_trans (mul_le_mul_of_nonneg_right lo' nn) pair.1,
    le_trans pair.2 (mul_le_mul_of_nonneg_right hi' nn)⟩

theorem eps_mono (m : ℕ) {k k' : ℕ} (h : k ≤ k') : eps m k ≤ eps m k' := by
  unfold eps
  have hk : (k:ℝ) ≤ k' := by exact_mod_cast h
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk (by norm_num))
    (delta_nonneg m)

theorem eps56_le (k : ℕ) (hk : k ≤ 1024) : eps 56 k ≤ 1 / 2^96 := by
  refine (eps_mono 56 hk).trans ?_
  unfold eps delta
  norm_num

/-- The source statement (`compare56`): modulus 56, tuples of at most 1024 entries. -/
theorem compare56 {J : Type} [Fintype J] [DecidableEq J]
    (n : Fintype.card J ≤ 1024) (F : (J → Fin 56) → ℝ) (pos : ∀ x, 0 ≤ F x) :
    ((1-1/2^96)*(𝔼 x, F x) ≤ 𝔼 h : J → Ans, F (code 56 ∘ h)) ∧
    ((𝔼 h : J → Ans, F (code 56 ∘ h)) ≤ (1+1/2^96)*(𝔼 x, F x)) := by
  have small : 2 * Fintype.card J * (56*56) ≤ 2^120 :=
    le_trans (Nat.mul_le_mul_right (56*56) (Nat.mul_le_mul_left 2 n)) (by norm_num)
  have c := compare 56 small F pos
  have e := eps56_le _ n
  have nn : 0 ≤ 𝔼 x, F x := Finset.expect_nonneg fun x _ => pos x
  exact ⟨le_trans (mul_le_mul_of_nonneg_right (by linarith) nn) c.1,
    le_trans c.2 (mul_le_mul_of_nonneg_right (by linarith) nn)⟩

#print axioms upper
#print axioms lower
#print axioms compare
#print axioms compare56
end
end Uniform2752.Salt
