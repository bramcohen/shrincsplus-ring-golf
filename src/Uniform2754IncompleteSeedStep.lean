import Uniform2754IncompleteSlots
import Uniform2754IncompleteTopSum
/-!
One block of the Incomplete suffix on the seed vector (judeallred-f1, CH40b).

The seed of the suffix fold (`IncompleteBlockFold.seed`) has no name in the latest word and none in
the two oldest windows.  On such a vector the reuse step of a block keeps a single term
(`contract_seed`): all reused names come from the one populated window, and the kept names `x`, `z`
of the other windows vanish.

`groupValue_seed` then bounds one penalty group of a merging block of capacity 29 and return fee
`rho / 2^11` on the seed by the natural-number sum `IncompleteTopEval.KN` over a fixed denominator,
given three bounds by numerators: the seed (`Vs` over `2^FV`, with the ordering `h!` and the scale
`2^(11 h)`), the word table (`wq` over `2^FW`) and the slot polynomials (`Bnd`, the digits of the
mask tables).  Nothing here is data.
-/
namespace Uniform2754.IncompleteSeedStep

open Finset BlockFold IncompleteBlockFold IncompleteSlots IncompleteCells IncompletePoly2
  IncompleteWordEval IncompleteMaskEval IncompleteMaskData IncompleteTopEval

/-! ### Lists of monomials as sums -/

theorem sum_flatMap_range {α : Type} (n : ℕ) (f : ℕ → List α) (F : α → ℚ≥0) :
    (((List.range n).flatMap f).map F).sum = ∑ i ∈ range n, ((f i).map F).sum := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.map_append, List.sum_append, ih, sum_range_succ]
    simp

theorem sum_filterMap_range {α : Type} (n : ℕ) (g : ℕ → Option α) (F : α → ℚ≥0) :
    (((List.range n).filterMap g).map F).sum
      = ∑ i ∈ range n, match g i with | none => 0 | some v => F v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filterMap_append, List.map_append, List.sum_append, ih, sum_range_succ]
    congr 1
    cases h : g n <;> simp [h]

/-- The monomials of a polynomial, summed. -/
theorem monsOf_sum (P : SPoly) (cap a : ℕ) (F : Mon → ℚ≥0) :
    ((monsOf P cap a).map F).sum = ∑ j ∈ range (cap - a + 1), ∑ l ∈ range (j + 1), ∑ e ∈ range (j + 1),
      if P j l e = 0 then 0 else F ⟨j, l, e, P j l e⟩ := by
  unfold monsOf
  rw [sum_flatMap_range]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_flatMap_range]
  refine sum_congr rfl fun l _ => ?_
  rw [sum_filterMap_range]
  refine sum_congr rfl fun e _ => ?_
  split_ifs <;> rfl

/-! ### The reuse step on the seed -/

theorem phi_zero : phi 0 0 0 = 1 := by simp [phi]

/-- **The reuse step on the seed keeps one term.** -/
theorem contract_seed (B : Block) (g : Group) (virt : ℕ → ℕ → ℚ≥0) (i L x y z : ℕ) :
    contract B g (seed virt) i L x y z
      = if x = 0 ∧ z = 0 ∧ g.lo ≤ y + L ∧ y + L ≤ g.hi ∧ i + y + L ≤ B.cap then
          virt i (y + L) * ((L.factorial * (y + L).choose L : ℕ) : ℚ≥0) else 0 := by
  unfold contract seed
  by_cases hx : x = 0 ∧ z = 0
  · obtain ⟨rfl, rfl⟩ := hx
    by_cases hc : g.lo ≤ y + L ∧ y + L ≤ g.hi ∧ i + y + L ≤ B.cap
    · rw [if_pos (by simpa using hc), if_pos ⟨rfl, rfl, hc⟩, sum_eq_single L]
      · simp [phi_zero]
      · intro j hj hne
        rw [mem_range] at hj
        refine sum_eq_zero fun c _ => ?_
        rw [if_neg (by dsimp only; omega), zero_mul]
      · intro h; exact absurd (mem_range.mpr (Nat.lt_succ_self L)) h
    · rw [if_neg (by simpa using hc), if_neg (fun h => hc h.2.2)]
  · have hr : ¬ (x = 0 ∧ z = 0 ∧ g.lo ≤ y + L ∧ y + L ≤ g.hi ∧ i + y + L ≤ B.cap) :=
      fun h => hx ⟨h.1, h.2.1⟩
    rw [if_neg hr]
    split_ifs
    · refine sum_eq_zero fun j hj => sum_eq_zero fun c _ => ?_
      rw [mem_range] at hj
      rw [if_neg (by dsimp only; omega), zero_mul]
    · rfl

theorem returns_seed_zero (B : Block) (g : Group) (virt : ℕ → ℕ → ℚ≥0) (a l i x y z : ℕ)
    (h : x ≠ 0 ∨ z ≠ 0) : returns B g (seed virt) a l i x y z = 0 := by
  unfold returns
  refine sum_eq_zero fun r _ => ?_
  rw [contract_seed, if_neg (fun hc => by rcases h with h | h; exact h hc.1; exact h hc.2.1), zero_mul]

/-! ### One term, in numerators -/

theorem term_bound (virt word mp : ℚ≥0) (rho vsn wn mdn c y l r : ℕ) (hy : y ≤ 29)
    (hv : virt * ((y + l + r).factorial : ℚ≥0) ≤ (vsn : ℚ≥0) * 2 ^ (11 * (y + l + r)) / 2 ^ FV)
    (hw : word ≤ (wn : ℚ≥0) / 2 ^ FW) (hm : mp ≤ (mdn : ℚ≥0) / (2 ^ D * 2 ^ (11 * l))) :
    word * (virt * (((l + r).factorial * (y + l + r).choose (l + r) : ℕ) : ℚ≥0)
        * (((c : ℕ) : ℚ≥0) * ((rho : ℚ≥0) / 2 ^ 11) ^ r)) * mp
      ≤ ((wn * (vsn * (c * rho ^ r)) * mdn * wt y : ℕ) : ℚ≥0)
          / ((Nat.factorial 29 : ℚ≥0) * 2 ^ (FV + FW + D)) := by
  have hy0 : (y.factorial : ℚ≥0) ≠ 0 := by exact_mod_cast y.factorial_ne_zero
  have h29 : ((Nat.factorial 29 : ℕ) : ℚ≥0) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero 29)
  have hfac : (((l + r).factorial * (y + l + r).choose (l + r) : ℕ) : ℚ≥0)
      = ((y + l + r).factorial : ℚ≥0) / (y.factorial : ℚ≥0) := by
    rw [eq_div_iff hy0]
    have := Nat.choose_mul_factorial_mul_factorial (show l + r ≤ y + l + r by omega)
    rw [show y + l + r - (l + r) = y by omega] at this
    have h2 : (l + r).factorial * (y + l + r).choose (l + r) * y.factorial = (y + l + r).factorial := by
      rw [← this]; ring
    exact_mod_cast h2
  have hwt : ((wt y : ℕ) : ℚ≥0) = 2 ^ (11 * y) * ((Nat.factorial 29 : ℚ≥0) / (y.factorial : ℚ≥0)) := by
    unfold wt
    rw [Nat.cast_mul, Nat.cast_div (Nat.factorial_dvd_factorial hy) hy0]
    norm_cast
  have e2 : (2 : ℚ≥0) ^ (11 * (y + l + r)) = 2 ^ (11 * y) * 2 ^ (11 * l) * (2 ^ 11) ^ r := by
    rw [← pow_mul, ← pow_add, ← pow_add]
    congr 1; ring
  have e3 : ((rho : ℚ≥0) / 2 ^ 11) ^ r = (rho : ℚ≥0) ^ r * ((2 ^ 11) ^ r)⁻¹ := by
    rw [div_pow, div_eq_mul_inv]
  set K : ℚ≥0 := ((c : ℕ) : ℚ≥0) * ((rho : ℚ≥0) ^ r * ((2 ^ 11) ^ r)⁻¹) / (y.factorial : ℚ≥0) with hK
  calc word * (virt * (((l + r).factorial * (y + l + r).choose (l + r) : ℕ) : ℚ≥0)
          * (((c : ℕ) : ℚ≥0) * ((rho : ℚ≥0) / 2 ^ 11) ^ r)) * mp
      = virt * ((y + l + r).factorial : ℚ≥0) * word * mp * K := by
        rw [hfac, e3, hK]; field_simp
    _ ≤ (vsn : ℚ≥0) * 2 ^ (11 * (y + l + r)) / 2 ^ FV * ((wn : ℚ≥0) / 2 ^ FW)
          * ((mdn : ℚ≥0) / (2 ^ D * 2 ^ (11 * l))) * K :=
        mul_le_mul' (mul_le_mul' (mul_le_mul' hv hw) hm) le_rfl
    _ = _ := by
        rw [hK, e2]
        push_cast
        rw [hwt, pow_add, pow_add]
        field_simp

/-! ### One penalty group on the seed -/

/-- The common denominator of the numerators of `KN`. -/
def Dn : ℚ≥0 := (Nat.factorial 29 : ℚ≥0) * 2 ^ (FV + FW + D)

/-- A penalty group whose monomials are those of the polynomials `P`. -/
def grp (lo hi : ℕ) (P : Bool → ℕ → ℕ → SPoly) : Group := ⟨lo, hi, fun good m a => monsOf (P good m a) 29 a⟩

section Grp

variable (B : Block) (hcap : B.cap = 29) (rho : ℕ) (hret : B.ret = (rho : ℚ≥0) / 2 ^ 11) (hmerge : B.merge = true)
  (lo hi : ℕ) (P : Bool → ℕ → ℕ → SPoly) (virt : ℕ → ℕ → ℚ≥0) (Vs : List (List ℕ))
  (MT : Bool → List (List P2)) (s : Cut) (Wk : Bool → List (List (List ℕ)))
  (hv : ∀ i h, i + h ≤ 29 → virt i h * (h.factorial : ℚ≥0) ≤ (look Vs i h : ℚ≥0) * 2 ^ (11 * h) / 2 ^ FV)
  (hw : ∀ good a m i, s.k ≤ a → a ≤ 29 → m < 16 → i ≤ a →
    B.word good m s.k (a - s.k) i ≤ (wq s.k Wk good a m i : ℚ≥0) / 2 ^ FW)
  (hP : ∀ good, ∀ a ≤ 29, ∀ m < 16, Bnd (tabAt (MT good) a m) (P good m a) (29 - a))

include hcap hret hv hw hP in
theorem ir_le (good : Bool) (a m j l e y i r : ℕ) (ha : a ≤ 29) (hka : s.k ≤ a) (hm : m < 16)
    (hia : i ≤ a) (hj : j ≤ 29 - a) (hl : l ≤ 29) (he : e ≤ 29) (hy : y ≤ 29) :
    B.word good m s.k (a - s.k) i
        * (contract B (grp lo hi P) (seed virt) i (l + r) 0 y 0 * (((a - i).choose r : ℕ) * B.ret ^ r))
        * P good m a j l e
      ≤ ((wq s.k Wk good a m i
          * (if lo ≤ y + l + r ∧ y + l + r ≤ hi ∧ i + (y + l + r) ≤ 29 then
              look Vs i (y + l + r) * binF rho (a - i) r else 0)
          * dg W (look (tabAt (MT good) a m) j e) l * wt y : ℕ) : ℚ≥0) / Dn := by
  rw [contract_seed, hcap, hret]
  by_cases hc : lo ≤ y + l + r ∧ y + l + r ≤ hi ∧ i + (y + l + r) ≤ 29
  · rw [if_pos hc, if_pos ⟨rfl, rfl, by show lo ≤ y + (l + r); omega, by show y + (l + r) ≤ hi; omega, by omega⟩,
      ← add_assoc]
    unfold binF Dn
    exact term_bound _ _ _ rho _ _ _ _ y l r hy (hv i (y + l + r) hc.2.2) (hw good a m i hka ha hm hia)
      (hP good a ha m hm j hj l hl e he)
  · rw [if_neg hc, if_neg (fun h => hc ⟨by have := h.2.2.1; change lo ≤ y + (l + r) at this; omega,
      by have := h.2.2.2.1; change y + (l + r) ≤ hi at this; omega, by have := h.2.2.2.2; omega⟩)]
    simp

include hcap hret hv hw hP in
theorem i_le (good : Bool) (a m j l e y : ℕ) (ha : a ≤ 29) (hka : s.k ≤ a) (hm : m < 16)
    (hj : j ≤ 29 - a) (hl : l ≤ 29) (he : e ≤ 29) (hy : y ≤ 29) :
    (∑ i ∈ range (a + 1), B.word good m s.k (a - s.k) i * returns B (grp lo hi P) (seed virt) a l i 0 y 0)
        * P good m a j l e
      ≤ (((∑ i ∈ range (a + 1), wq s.k Wk good a m i * retN rho lo hi Vs a i l y)
          * dg W (look (tabAt (MT good) a m) j e) l * wt y : ℕ) : ℚ≥0) / Dn := by
  have e1 : (∑ i ∈ range (a + 1), wq s.k Wk good a m i * retN rho lo hi Vs a i l y)
        * dg W (look (tabAt (MT good) a m) j e) l * wt y
      = ∑ i ∈ range (a + 1), ∑ r ∈ range (min (a - i) (hi - l) + 1),
          wq s.k Wk good a m i
            * (if lo ≤ y + l + r ∧ y + l + r ≤ hi ∧ i + (y + l + r) ≤ 29 then
                look Vs i (y + l + r) * binF rho (a - i) r else 0)
            * dg W (look (tabAt (MT good) a m) j e) l * wt y := by
    unfold retN
    rw [sum_mul, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum, sum_mul, sum_mul]
  rw [e1, Nat.cast_sum, sum_div, sum_mul]
  refine sum_le_sum fun i hia => ?_
  rw [mem_range] at hia
  rw [Nat.cast_sum, sum_div]
  unfold returns
  rw [mul_sum, sum_mul]
  exact sum_le_sum fun r _ =>
    ir_le B hcap rho hret lo hi P virt Vs MT s Wk hv hw hP good a m j l e y i r ha hka hm (by omega) hj hl he hy

include hcap hret hmerge hv hw hP in
theorem xyz_le (good : Bool) (a m j l e : ℕ) (ha : a ≤ 29) (hm : m < 16) (hj : j ≤ 29 - a)
    (hl : l ≤ j) (he : e ≤ j) (w : ℚ≥0) (hw' : w = P good m a j l e) :
    ∑ x ∈ range 30, ∑ y ∈ range 30, ∑ z ∈ range 30,
        (if j + a ≤ 29 ∧ l ≤ min hi (29 - a) ∧ s.k ≤ a ∧ x + y + z + j + a ≤ 29
            ∧ target B s.k a ⟨j, l, e, w⟩ x y z = s then
          (∑ i ∈ range (a + 1), B.word good m s.k (a - s.k) i * returns B (grp lo hi P) (seed virt) a l i x y z) * w
        else 0)
      ≤ ∑ y ∈ range 30,
          ((if l ≤ min hi (29 - a) ∧ s.k ≤ a ∧ y + j + a ≤ 29 ∧ s.a = a - s.k + e ∧ s.u = j - e + y then
            (∑ i ∈ range (a + 1), wq s.k Wk good a m i * retN rho lo hi Vs a i l y)
              * dg W (look (tabAt (MT good) a m) j e) l * wt y else 0 : ℕ) : ℚ≥0) / Dn := by
  have hz : ∀ x y z, (x ≠ 0 ∨ z ≠ 0) →
      (∑ i ∈ range (a + 1), B.word good m s.k (a - s.k) i * returns B (grp lo hi P) (seed virt) a l i x y z) * w = 0 := by
    intro x y z h
    rw [sum_eq_zero fun i _ => by rw [returns_seed_zero B _ virt a l i x y z h, mul_zero], zero_mul]
  rw [sum_eq_single 0]
  · refine sum_le_sum fun y hy => ?_
    rw [mem_range] at hy
    rw [sum_eq_single 0]
    · by_cases hc : j + a ≤ 29 ∧ l ≤ min hi (29 - a) ∧ s.k ≤ a ∧ 0 + y + 0 + j + a ≤ 29
          ∧ target B s.k a ⟨j, l, e, w⟩ 0 y 0 = s
      · obtain ⟨_, h2, h3, h4, ht⟩ := hc
        have ta := congrArg Cut.a ht
        have tu := congrArg Cut.u ht
        simp only [target, hmerge, if_true] at ta tu
        rw [if_pos ⟨‹_›, h2, h3, h4, ht⟩, if_pos ⟨h2, h3, by omega, by omega, by omega⟩, hw']
        exact i_le B hcap rho hret lo hi P virt Vs MT s Wk hv hw hP good a m j l e y ha h3 hm hj (by omega) (by omega) (by omega)
      · rw [if_neg hc]; exact zero_le
    · intro z _ hz0
      split_ifs
      · exact hz 0 y z (Or.inr hz0)
      · rfl
    · intro h; exact absurd (mem_range.mpr (by norm_num)) h
  · intro x _ hx0
    refine sum_eq_zero fun y _ => sum_eq_zero fun z _ => ?_
    split_ifs
    · exact hz x y z (Or.inl hx0)
    · rfl
  · intro h; exact absurd (mem_range.mpr (by norm_num)) h

include hcap hret hmerge hv hw hP in
/-- **One penalty group on the seed**, bounded by the numerators over `Dn`.  States with a name in
either of the two oldest windows get nothing. -/
theorem groupValue_seed :
    groupValue B (grp lo hi P) (seed virt) s
      ≤ if s.c = 0 ∧ s.d = 0 then (KN rho lo hi s.k Vs MT Wk s.a s.u : ℚ≥0) / Dn else 0 := by
  unfold groupValue
  rw [hcap]
  simp only [Nat.reduceAdd]
  by_cases hs : s.c = 0 ∧ s.d = 0
  · rw [if_pos hs]
    unfold KN
    simp only [Nat.cast_sum, sum_div]
    refine sum_le_sum fun a ha => sum_le_sum fun good _ => sum_le_sum fun m hm => ?_
    rw [mem_range] at ha hm
    show ((monsOf (P good m a) 29 a).map _).sum ≤ _
    rw [monsOf_sum]
    refine sum_le_sum fun j hj => sum_le_sum fun l hl => sum_le_sum fun e he => ?_
    rw [mem_range] at hj hl he
    split_ifs with h0
    · exact zero_le
    · exact xyz_le B hcap rho hret hmerge lo hi P virt Vs MT s Wk hv hw hP good a m j l e (by omega) hm (by omega)
        (by omega) (by omega) _ rfl
  · rw [if_neg hs]
    refine le_of_eq (sum_eq_zero fun a _ => sum_eq_zero fun good _ => sum_eq_zero fun m _ => ?_)
    show ((monsOf (P good m a) 29 a).map _).sum = 0
    rw [monsOf_sum]
    refine sum_eq_zero fun j _ => sum_eq_zero fun l _ => sum_eq_zero fun e _ => ?_
    split_ifs with h0
    · rfl
    · refine sum_eq_zero fun x _ => sum_eq_zero fun y _ => sum_eq_zero fun z _ => ?_
      split_ifs with hc
      · have tc := congrArg Cut.c hc.2.2.2.2
        have td := congrArg Cut.d hc.2.2.2.2
        simp only [target, hmerge, if_true] at tc td
        have hz : z ≠ 0 := fun h => hs ⟨tc.symm, by rw [← td, h]⟩
        rw [sum_eq_zero fun i _ => by rw [returns_seed_zero B _ virt a _ i x y z (Or.inr hz), mul_zero], zero_mul]
      · rfl

end Grp

#print axioms groupValue_seed
#print axioms contract_seed
#print axioms term_bound

end Uniform2754.IncompleteSeedStep
