import Mathlib
import Uniform2752LargeFirstMix
import Uniform2752LargeRetained

/-! # Retained First and Middle rows at 2752

Parametric transcription of RetainedContact2752 §§1–9 and
RetainedRows2752 §§1,3–4.

* The interval and completion lemmas count words only through the
  first divergence. The chronological bound works on compatible
  prefixes. The root lemmas keep assigned tails distinct until the
  selected-site bound has been applied.
* `Family.bound` combines the transport and per-history inequalities.
  `Trial.bound` collects the front payment once per tag. The guard,
  exact-mask, free-turn and directed cell lemmas support the local
  arithmetic checks.
* `Band.quote` passes from supported branches to endpoint totals.
  Use `first_row` and `middle_row` for the corresponding hypotheses of
  `heavy_of_retained`. The early row includes its spill. The middle
  spill is accounted for outside this comparison.

The physical record correspondence, local transition and root price
estimates, positive cover, expansion into the two directed actions,
and their numerical certificates are inputs. This module does not
assert that particular finite tables meet those inputs.
-/

/-! RetainedContact2752 §2. Keep the divergent bit and resample
all bits off the read interval. The rank is a separate coordinate. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

abbrev Bits := Fin 4 → Bool

def Cut (w v : Bits) (a d : ℕ) : Prop :=
  a ≤ d ∧ d ≤ 4 ∧ (∀ i : Fin 4, a ≤ i.val → i.val < d → v i = w i) ∧
    ∀ i : Fin 4, i.val = d → v i ≠ w i

theorem cut_exists (w v : Bits) (a : ℕ) (ha : a ≤ 4) : ∃ d, Cut w v a d := by
  let s := univ.filter fun i : Fin 4 => a ≤ i.val ∧ v i ≠ w i
  by_cases h : s.Nonempty
  · have m := (mem_filter.mp (min'_mem s h)).2
    refine ⟨(s.min' h).val,m.1,(s.min' h).isLt.le,?_,?_⟩
    · intro i ai lt
      by_contra ne
      exact (not_lt.mpr (min'_le s i (mem_filter.mpr ⟨mem_univ _,ai,ne⟩))) lt
    · intro i eq
      exact (Fin.ext eq : i = s.min' h) ▸ m.2
  · refine ⟨4,ha,le_rfl,?_,?_⟩
    · intro i ai _
      by_contra ne
      exact h ⟨i,mem_filter.mpr ⟨mem_univ _,ai,ne⟩⟩
    · intro i eq
      omega

theorem Cut.unique {w v : Bits} {a d e : ℕ} (h : Cut w v a d) (g : Cut w v a e) : d = e := by
  obtain ⟨ad,hd,p,n⟩ := h
  obtain ⟨ae,he,q,m⟩ := g
  rcases lt_trichotomy d e with l|l|l
  · exact False.elim (n ⟨d,by omega⟩ rfl (q _ ad l))
  · exact l
  · exact False.elim (m ⟨e,by omega⟩ rfl (p _ ae l))

def readSet (a d : ℕ) : Finset (Fin 4) :=
  univ.filter fun i => a ≤ i.val ∧ i.val < min 4 (d+1)

theorem Cut.preserve {w v u : Bits} {a d : ℕ} (h : Cut w v a d)
    (eq : ∀ i ∈ readSet a d, u i = v i) : Cut w u a d := by
  obtain ⟨ad,hd,p,n⟩ := h
  refine ⟨ad,hd,?_,?_⟩
  · intro i ai lt
    rw [eq i (mem_filter.mpr ⟨mem_univ _,ai,by omega⟩)]
    exact p i ai lt
  · intro i e
    rw [eq i (mem_filter.mpr ⟨mem_univ _,by omega,by omega⟩)]
    exact n i e

def flip (s : Finset (Fin 4)) (x v : Bits) : Bits :=
  fun i => if i ∈ s then v i else xor (x i) (v i)

theorem flip_twice (s : Finset (Fin 4)) (x : Bits) :
    Function.Involutive (flip s x) := by
  intro v
  funext i
  unfold flip
  by_cases hi : i ∈ s <;> cases x i <;> simp [hi]

theorem flip_cut {w v : Bits} {a d : ℕ} (h : Cut w v a d) (x : Bits) :
    Cut w (flip (readSet a d) x v) a d :=
  h.preserve fun _ hi => if_pos hi

def completions (s : Finset (Fin 4)) (v : Bits) :
    {u : Bits // ∀ i ∈ s, u i = v i} ≃ (↥(sᶜ) → Bool) where
  toFun u i := u.val i.val
  invFun f := ⟨fun i => if hi : i ∈ s then v i else f ⟨i,mem_compl.mpr hi⟩,
    fun i hi => dif_pos hi⟩
  left_inv u := by
    ext i
    dsimp
    split
    · exact (u.property i (by assumption)).symm
    · rfl
  right_inv f := by
    funext i
    exact dif_neg (mem_compl.mp i.property)

theorem completion_count (s : Finset (Fin 4)) (v : Bits) :
    Fintype.card {u : Bits // ∀ i ∈ s, u i = v i} = 2^(4-s.card) := by
  rw [Fintype.card_congr (completions s v),Fintype.card_fun,Fintype.card_bool,
    Fintype.card_coe,card_compl,Fintype.card_fin]

theorem read_fraction (s : Finset (Fin 4)) :
    (2:ℚ)^s.card / 16 * 2^(4-s.card) = 1 := by
  have h : s.card ≤ 4 := by simpa using card_le_univ s
  rw [div_mul_eq_mul_div,← pow_add,Nat.add_sub_of_le h]
  norm_num

end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained

/-! RetainedContact2752 §§2,7,8. Count direction words with a
specified first divergence, including the carry case d = 4. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

def patternAt (w : Bits) (d : ℕ) : Bits :=
  fun i => if i.val = d then !(w i) else w i

theorem cut_iff (w v : Bits) {a d : ℕ} (ha : a ≤ d) (hd : d ≤ 4) :
    Cut w v a d ↔ ∀ i ∈ readSet a d, v i = patternAt w d i := by
  constructor
  · intro h i hi
    obtain ⟨ai,di⟩ := (mem_filter.mp hi).2
    unfold patternAt
    split
    · rename_i eq
      have ne := h.2.2.2 i eq
      cases hv : v i <;> cases hw : w i <;> simp_all
    · exact h.2.2.1 i ai (by omega)
  · intro same
    have h : Cut w (patternAt w d) a d := by
      refine ⟨ha,hd,?_,?_⟩
      · intro i _ lt
        exact if_neg lt.ne
      · intro i e
        simp [patternAt,e]
    exact h.preserve same

theorem read_card (a d : ℕ) : (readSet a d).card = min 4 (d+1) - a := by
  have eq : (readSet a d).image Fin.val = Ico a (min 4 (d+1)) := by
    ext i
    rw [mem_image,mem_Ico]
    constructor
    · rintro ⟨j,hj,rfl⟩
      exact (mem_filter.mp hj).2
    · rintro ⟨lo,hi⟩
      exact ⟨⟨i,by omega⟩,mem_filter.mpr ⟨mem_univ _,lo,hi⟩,rfl⟩
  rw [← card_image_of_injective _ Fin.val_injective,eq,Nat.card_Ico]

theorem draw_count (w : Bits) {a d : ℕ} (ha : a ≤ d) (hd : d ≤ 4) :
    Fintype.card {v : Bits // Cut w v a d} =
      if d < 4 then 2^(3+a-d) else 2^a := by
  let e := Equiv.subtypeEquivRight (fun v => cut_iff w v ha hd)
  rw [Fintype.card_congr e,completion_count,read_card]
  split <;> congr 1 <;> omega

def reorient (w u v : Bits) : Bits := fun i => xor (xor (w i) (u i)) (v i)

theorem reorient_twice (w u : Bits) : Function.Involutive (reorient w u) := by
  intro v
  funext i
  unfold reorient
  cases w i <;> cases u i <;> cases v i <;> rfl

theorem reorient_cut (w u v : Bits) (a d : ℕ) :
    Cut u (reorient w u v) a d ↔ Cut w v a d := by
  have e (i : Fin 4) : reorient w u v i = u i ↔ v i = w i := by
    unfold reorient
    cases w i <;> cases u i <;> cases v i <;> decide
  simp only [Cut,Ne,e]

end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained

/-! RetainedContact2752 §4. With the partial matching fixed,
bound continuations uniformly over compatible prefixes. In particular
a prescribed head has at most one candidate from the last record. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
variable {L : Type} [Fintype L]

theorem basic {q D P : ℚ} (pos : 0 < q) (d : 0 ≤ D) (price : q ≤ P) :
    (q-D) * (P/q) ≤ P-D := by
  rw [← mul_div_assoc,div_le_iff₀ pos]
  nlinarith [mul_le_mul_of_nonneg_left price d]

theorem basic_sum (s : Finset L) (f : L → ℚ) (D : ℕ) (P : ℚ)
    (pos : 0 < (Fintype.card L : ℚ)) (price : (Fintype.card L : ℚ) ≤ P)
    (distinct : s.card + D ≤ Fintype.card L)
    (cap : ∀ l ∈ s, f l ≤ P / Fintype.card L) :
    ∑ l ∈ s, f l ≤ P - D := by
  refine (sum_le_sum cap).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have h : (s.card : ℚ) + D ≤ Fintype.card L := by exact_mod_cast distinct
  have n := pos.le.trans price
  exact (mul_le_mul_of_nonneg_right (le_sub_iff_add_le.mpr h)
    (div_nonneg n pos.le)).trans (basic pos (by positivity) price)

theorem one_head (f : L → ℚ) (tail : L) (Δ : ℚ)
    (wrong : ∀ l, l ≠ tail → f l = 0) (right : f tail ≤ Δ/2048) :
    (∑ l, f l) ≤ Δ/2048 := by
  rw [sum_eq_single tail]
  · exact right
  · exact fun l _ ne => wrong l ne
  · simp

theorem prescribed_bit (bit : Bool) :
    (∑ b : Bool, if b = bit then (1:ℚ)/2 else 0) = 1/2 := by simp
end

structure Layer (S L : Type) [Fintype L] (ok : S → Prop) where
  next : S → L → S
  weight : S → L → ℚ
  nn : ∀ s, ok s → ∀ l, 0 ≤ weight s l
  advance : ∀ s, ok s → ∀ l, weight s l ≠ 0 → ok (next s l)
  price : ℚ
  nonneg : 0 ≤ price
  localSum : ∀ s, ok s → ∑ l, weight s l ≤ price

variable {S L : Type} [Fintype L] {ok : S → Prop}

def suffix : List (Layer S L ok) → S → ℚ
  | [], _ => 1
  | x :: xs, s => ∑ l, x.weight s l * suffix xs (x.next s l)

theorem chronological (xs : List (Layer S L ok)) (s : S) (hs : ok s) :
    suffix xs s ≤ (xs.map Layer.price).prod := by
  induction xs generalizing s with
  | nil => exact le_rfl
  | cons x xs ih =>
    rw [suffix,List.map_cons,List.prod_cons]
    have nn : 0 ≤ (xs.map Layer.price).prod := by
      apply List.prod_nonneg
      intro a ha
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp ha
      exact y.nonneg
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (x.localSum s hs) nn)
    rw [sum_mul]
    apply sum_le_sum
    intro l _
    by_cases h : x.weight s l = 0
    · simp [h]
    exact mul_le_mul_of_nonneg_left (ih _ (x.advance s hs l h)) (x.nn s hs l)

end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained

/-! RetainedContact2752 §§5–6. Eliminate one root at a time.
Apply the selected-sites envelope before dropping injectivity.
The nonhead base already includes its own distinct-label deduction. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {X Y : Type} [Fintype X] [Fintype Y]

def roots (f : Y → Option X) := univ.filter fun y => (f y).isSome = true

def alpha (a : X → ℚ) : Option X → ℚ
  | none => 1
  | some x => a x

def factor (p : Y → ℚ) (d : X → Y → ℚ) (y : Y) : Option X → ℚ
  | none => p y
  | some x => d x y

omit [Fintype X] in
theorem alpha_prod (a : X → ℚ) (f : Y → Option X) (h : Set.InjOn f ↑(roots f)) :
    ∏ x ∈ (roots f).image f, alpha a x = ∏ y, alpha a (f y) := by
  rw [prod_image h]
  apply prod_subset (filter_subset _ _)
  intro y _ hy
  simp only [mem_filter,mem_univ,true_and] at hy
  cases e : f y with
  | none => rfl
  | some x => simp [e] at hy

theorem eliminate [DecidableEq Y] (p : Y → ℚ) (a : X → ℚ) (d : X → Y → ℚ) (H : ℚ)
    (P : ∀ y, 0 ≤ p y) (A : ∀ x, 0 ≤ a x) (D : ∀ x y, 0 ≤ d x y) (hH : 0 ≤ H)
    (cost : Finset (Option X) → ℚ)
    (selected : ∀ J, none ∉ J → cost J ≤ H * ∏ x ∈ J, alpha a x) :
    (∑ f : Y → Option X, if Set.InjOn f ↑(roots f) then
      cost ((roots f).image f) * ∏ y, factor p d y (f y) else 0) ≤
        H * ∏ y, (p y + ∑ x, a x * d x y) := by
  let g (y : Y) (x : Option X) := alpha a x * factor p d y x
  have fn (y : Y) (x : Option X) : 0 ≤ factor p d y x := by
    cases x with
    | none => exact P y
    | some x => exact D x y
  have eq (y : Y) : p y + ∑ x, a x * d x y = ∑ x, g y x := by
    rw [Fintype.sum_option]
    simp only [g,alpha,factor,one_mul]
  simp_rw [eq]
  rw [Fintype.prod_sum,mul_sum]
  apply sum_le_sum
  intro f _
  split
  · rename_i inj
    have hn : none ∉ (roots f).image f := by
      intro h
      obtain ⟨y,hy,he⟩ := mem_image.mp h
      simp [roots,he] at hy
    have h := selected _ hn
    rw [alpha_prod a f inj] at h
    simp only [g,prod_mul_distrib,← mul_assoc]
    exact mul_le_mul_of_nonneg_right h (prod_nonneg fun y _ => fn y _)
  · apply mul_nonneg hH
    refine prod_nonneg fun y _ => mul_nonneg ?_ (fn y _)
    cases f y with
    | none => exact zero_le_one
    | some x => exact A x

/-- Simultaneous first-root form (5). Only the supplied subset is
passed to the joint estimate. The omitted sites keep their base. -/
theorem simultaneous [DecidableEq Y] (p inc : Y → ℚ) (H : ℚ) (P : ∀ y, 0 ≤ p y)
    (acquire : Finset Y → ℚ) (bound : ∀ J, acquire J ≤ H * ∏ y ∈ J, inc y) :
    (∑ J ∈ (univ : Finset Y).powerset, acquire J * ∏ y ∈ univ \ J, p y) ≤
      H * ∏ y, (inc y + p y) := by
  rw [prod_add,mul_sum]
  apply sum_le_sum
  intro J _
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (bound J) (prod_nonneg fun y _ => P y)

theorem eliminate_all (fee : ℕ → ℚ) (mass : ℕ → ℚ) (n : ℕ)
    (nn : ∀ i < n, 0 ≤ fee i)
    (step : ∀ i < n, mass i ≤ fee i * mass (i+1)) :
    mass 0 ≤ (∏ i ∈ range n, fee i) * mass n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ,mul_assoc]
    exact (ih (fun i hi => nn i (by omega)) (fun i hi => step i (by omega))).trans
      (mul_le_mul_of_nonneg_left (step n (by omega))
        (prod_nonneg fun i hi => nn i (by have := mem_range.mp hi; omega)))

end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained

/-! RetainedContact2752 §§4–6. Discount only used donors. Pay the
reciprocal product once for the entire root while tails are distinct. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

theorem short_lag {v : ℕ} (h : v ≤ 10) :
    (2048:ℚ) / 2^v = 1 + (2^(11-v) - 1) := by
  rw [add_comm,sub_add_cancel,div_eq_iff (by positivity),← pow_add,Nat.sub_add_cancel (by omega)]
  norm_num

theorem long_lag {v count : ℕ} (h : 11 ≤ v)
    (cap : count ≤ (2^v+2048)/2049) : (2048:ℚ) * count ≤ 2^v := by
  have e : (2:ℕ)^v = 2048 * 2^(v-11) := by
    rw [show 2048 = (2:ℕ)^11 by norm_num,← pow_add,Nat.add_sub_of_le h]
  rw [e] at cap
  have le : 2048 * count ≤ 2^v := by rw [e]; omega
  exact_mod_cast le

section
variable {X Y : Type} [Fintype X] [Fintype Y]

theorem discount [DecidableEq X] (d : X → ℚ) (f : Y ↪ X) (pos : ∀ x, 0 < d x)
    (cap : ∀ x, d x ≤ 1) (fee : Y → ℚ) (nn : ∀ y, 0 ≤ fee y) :
    (∏ y, fee y) ≤ (∏ x, d x)⁻¹ * ∏ y, (d (f y) * fee y) := by
  have lower : (∏ x, d x) ≤ ∏ y, d (f y) := by
    rw [← prod_image f.injective.injOn]
    have e : (∏ x ∈ univ.image f, d x) * (∏ x ∈ (univ.image f)ᶜ, d x) = ∏ x, d x :=
      prod_mul_prod_compl _ _
    rw [← e]
    exact mul_le_of_le_one_right (prod_nonneg fun x _ => (pos x).le)
      (prod_le_one (fun x _ => (pos x).le) fun x _ => cap x)
  rw [prod_mul_distrib,← mul_assoc]
  have h : 1 ≤ (∏ x, d x)⁻¹ * ∏ y, d (f y) := by
    rw [le_inv_mul_iff₀ (prod_pos fun x _ => pos x),mul_one]
    exact lower
  exact le_mul_of_one_le_left (prod_nonneg fun y _ => nn y) h

theorem first_heads [DecidableEq Y] (direct rest : Y → ℚ) (H : ℚ) (part : Finset Y → ℚ)
    (check : ∀ s, part s ≤ H * (∏ y ∈ s, direct y) * ∏ y ∈ univ \ s, rest y) :
    (∑ s ∈ univ.powerset, part s) ≤ H * ∏ y, (direct y + rest y) := by
  rw [prod_add,mul_sum]
  apply sum_le_sum
  intro s _
  rw [← mul_assoc]
  exact check s
end

end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained

/-! RetainedContact2752 §§2–3. Distribute mass onto completed records
before bounding fixed histories. In particular, no cancellation of a
possibly zero tariff is needed. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

section
variable {I : Type} [Fintype I]

def reads (s : I → Finset (Fin 4)) : ℚ := ∏ i, (2:ℚ)^(s i).card

theorem read_pos (s : I → Finset (Fin 4)) : 0 < reads s :=
  prod_pos fun _ _ => by positivity

theorem complete_weight [DecidableEq I] (s : I → Finset (Fin 4)) (v : I → Bits) :
    let C := ∀ i, {u : Bits // ∀ j ∈ s i, u j = v i j}
    (Fintype.card C : ℚ) * (reads s / 16^Fintype.card I) = 1 := by
  dsimp only
  rw [Fintype.card_pi,Nat.cast_prod,reads,← Finset.card_univ,← prod_const,← prod_div_distrib,
    ← prod_mul_distrib]
  apply prod_eq_one
  intro i _
  rw [completion_count,Nat.cast_pow,Nat.cast_ofNat,mul_comm]
  exact read_fraction _

theorem orders_weight (n : ℕ) :
    (∑ _ : Equiv.Perm (Fin n), (1:ℚ) / n.factorial) = 1 := by
  rw [sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul,
    ← mul_div_assoc,mul_one,div_self (by positivity)]

end

variable {T X : Type} [Fintype T] [Fintype X]

/-- The input relation lists all orders and completions, with
multiplicity. Each projected term must distribute unit mass. -/
theorem distribute (weight : T → ℚ) (share : T → X → ℚ)
    (unit : ∀ t, ∑ x, share t x = 1) :
    (∑ t, weight t) = ∑ x, ∑ t, weight t * share t x := by
  rw [sum_comm]
  simp only [← mul_sum,unit,mul_one]

structure HistoryCost where
  owner : ℚ
  guard : ℚ
  fees : ℚ
  arrivals : ℚ
  rank : ℚ
  rank_nn : 0 ≤ rank
  bits : ℚ
  bits_pos : 0 < bits

namespace HistoryCost
variable (c : HistoryCost)

def quote := c.owner * c.guard * c.fees * c.arrivals * c.rank

def projected := c.rank * c.bits

def tape (β H : ℚ) := c.owner * β * H * c.guard * c.fees * c.arrivals / c.bits

theorem cancel (β H : ℚ) : c.projected * c.tape β H = β * H * c.quote := by
  unfold projected tape quote
  have h := c.bits_pos.ne'
  field_simp

end HistoryCost

/-- (2) and (3) combined without dividing by Q. -/
theorem history_sum (c : X → HistoryCost) (β H : ℚ)
    (weight : T → ℚ) (share : T → X → ℚ) (bill : X → ℚ)
    (unit : ∀ t, ∑ x, share t x = 1)
    (transport : ∀ x, (∑ t, weight t * share t x) ≤ (c x).projected * bill x)
    (fixed : ∀ x, bill x ≤ (c x).tape β H) :
    (∑ t, weight t) ≤ β * H * ∑ x, (c x).quote := by
  rw [distribute weight share unit,mul_sum]
  apply sum_le_sum
  intro x _
  rw [← HistoryCost.cancel]
  exact (transport x).trans (mul_le_mul_of_nonneg_left (fixed x)
    (mul_nonneg (c x).rank_nn (c x).bits_pos.le))

theorem two_exits {a b x y H : ℚ} (left : a ≤ (1/2) * H * x)
    (right : b ≤ (1/2) * H * y) : a + b ≤ H * ((x+y)/2) := by
  exact (add_le_add left right).trans_eq (by ring)

theorem direction_sum {X' : Type} [Fintype X'] (e : X ≃ X') (p : X → ℚ) (q : X' → ℚ)
    (preserves : ∀ x, p x = q (e x)) : (∑ x, p x) = ∑ x, q x :=
  Fintype.sum_equiv e p q preserves

end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained

/-! RetainedContact2752 §§1,5,6,9. Charge a free change by removing
one fee only. The shift register sees the original miss set. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained
open Finset FirstCover
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

def active (j : ℕ) (M : Finset ℕ) : Bool := decide (∃ t ∈ M, j < t ∧ t ≤ 35)

def shift (f : Fin 8) (b : Bool) : Fin 8 := ⟨(2*f.val+b.toNat)%8, Nat.mod_lt _ (by decide)⟩

def payable (j : ℕ) (M : Finset ℕ) : Change → Finset ℕ
  | .free t => (M.erase j).erase t
  | _ => M.erase j

def maskStep (j : ℕ) (M : Finset ℕ) (H : ℕ → ℚ) (f : Fin 8) (c : Change) :=
  (shift f (active j M), ∏ t ∈ payable j M c, H t)

theorem free_activity (j t : ℕ) (M : Finset ℕ) (H : ℕ → ℚ) (f : Fin 8)
    (mem : t ∈ M) (hj : j < t) (ht : t ≤ 35) :
    (maskStep j M H f (.free t)).1 = shift f true ∧
    (maskStep j M H f (.free t)).2 * H t = (maskStep j M H f .normal).2 := by
  constructor
  · have a : active j M = true := decide_eq_true ⟨t,mem,hj,ht⟩
    simp only [maskStep,a]
  · exact prod_erase_mul _ H (mem_erase.mpr ⟨hj.ne',mem⟩)

theorem free_resolved (j t : ℕ) (M : Finset ℕ) (H : ℕ → ℚ) (f : Fin 8) (h : t ∉ M) :
    maskStep j M H f (.free t) = maskStep j M H f .normal := by
  simp only [maskStep,payable,erase_eq_of_notMem (fun e => h (mem_of_mem_erase e) : t ∉ M.erase j)]

theorem flag_memory (f : Fin 8) (a b c : Bool) :
    let out := shift (shift (shift f a) b) c
    out.val / 2 = 2*a.toNat + b.toNat ∧ out.val / 4 = a.toNat := by
  simp only [shift]
  have bits (x : Bool) : x.toNat ≤ 1 := by cases x <;> decide
  have := bits a
  have hb := bits b
  have hc := bits c
  omega

def guardExtra (triple : Bool) (n : ℕ) :=
  if n = 9 then (if triple then 15 else 27)
  else if n = 10 then (if triple then 3 else 63)
  else if 11 ≤ n ∧ n ≤ 12 then 3
  else if 13 ≤ n ∧ n ≤ 16 ∧ triple = false then 3 else 0

theorem guard_nine : (403 : ℚ)/15 ≤ guardExtra false 9 := by
  norm_num [guardExtra]

theorem guard_ten : (10 : ℚ) - 7 ≤ guardExtra true 10 ∧
    (22 : ℚ) + 26 * (31/15) - 13 ≤ guardExtra false 10 := by
  norm_num [guardExtra]

theorem guard_far (b : Bool) {n : ℕ} (h : 17 ≤ n) : guardExtra b n = 0 := by
  unfold guardExtra
  split_ifs <;> omega

def forcedFee (m : ℕ) (price : ℕ → ℚ) (c : Change) :=
  match c with
  | .forced _ => if m = 0 then 0 else price (m-1)
  | _ => price m

theorem compulsory (m t : ℕ) (price : ℕ → ℚ) :
    forcedFee 0 price (.forced t) = 0 ∧ forcedFee (m+1) price (.forced t) = price m := by
  simp [forcedFee]

end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained

/-! RetainedContact2752 §§1–7. A fixed bucket of histories has
one front coefficient. No front price per route or per matching. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained
open Finset FirstCover
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

/-- Data for the relaxed chronological sum at one history.
The transition comparison is local to each remaining root. -/
structure Schedule (c : HistoryCost) (β H : ℚ) where
  S : Type
  L : Type
  [finL : Fintype L]
  ok : S → Prop
  M : Type
  [finM : Fintype M]
  coeff : M → ℚ
  nn : ∀ m, 0 ≤ coeff m
  list : M → List (Layer S L ok)
  init : M → S
  start : ∀ m, ok (init m)
  fee : ℕ → ℚ
  mass : ℕ → ℚ
  n : ℕ
  nnFee : ∀ i < n, 0 ≤ fee i
  initial : (∑ m, coeff m * ((list m).map Layer.price).prod) ≤ mass 0
  eliminate : ∀ i < n, mass i ≤ fee i * mass (i+1)
  tariff : (∏ i ∈ range n, fee i) * mass n = c.tape β H

attribute [instance] Schedule.finL Schedule.finM

variable {c : HistoryCost} {β H : ℚ}

def Schedule.bill (a : Schedule c β H) := ∑ m, a.coeff m * suffix (a.list m) (a.init m)

theorem Schedule.fixed (a : Schedule c β H) : a.bill ≤ c.tape β H := by
  refine le_trans ?_ (a.initial.trans ((eliminate_all a.fee a.mass a.n a.nnFee a.eliminate).trans_eq
    a.tariff))
  exact sum_le_sum fun m _ => mul_le_mul_of_nonneg_left
    (chronological _ _ (a.start m)) (a.nn m)

structure Family (β H : ℚ) where
  T : Type
  X : Type
  [ft : Fintype T]
  [fx : Fintype X]
  cost : X → HistoryCost
  schedule : ∀ x, Schedule (cost x) β H
  weight : T → ℚ
  share : T → X → ℚ
  distributed : ∀ t, ∑ x, share t x = 1
  compatible : ∀ x, (∑ t, weight t * share t x) ≤ (cost x).projected * (schedule x).bill

attribute [instance] Family.ft Family.fx

def Family.left (p : Family β H) := ∑ t, p.weight t

def Family.right (p : Family β H) := ∑ x, (p.cost x).quote

theorem Family.bound (p : Family β H) : p.left ≤ β * H * p.right :=
  history_sum p.cost β H p.weight p.share (fun x => (p.schedule x).bill)
    p.distributed p.compatible (fun x => (p.schedule x).fixed)

theorem normal (p : Family 1 H) : p.left ≤ H * p.right := by
  simpa only [one_mul] using p.bound

theorem near (p q : Family (1/2) H) :
    p.left + q.left ≤ H * ((p.right+q.right)/2) := two_exits p.bound q.bound

def mixture (v : Front) (j : ℕ) (p : Change → ℚ) :=
  v.normal * p .normal + Front.total (v.free j) (fun t => p (.free t)) +
    Front.total (v.force j) (fun t => p (.forced t))

theorem tags (v : Front) {j : ℕ} (hj : j ≤ 35) (p : Change → ℚ)
    (zero : ℚ) (age : Fin 6 → ℚ) (hz : zero ≤ v.zero * p .normal)
    (ha : ∀ z : Fin 6, age z ≤ v.mass z *
      ((∑ w, p (readWord (z.val+1) j w)) / (Fintype.card (Fin (z.val+1+1) → Bool) : ℚ))) :
    zero + ∑ z, age z ≤ mixture v j p := by
  rw [mixture,Front.mix_eq v j hj p]
  simp_rw [word_average] at ha
  exact add_le_add hz (sum_le_sum fun z _ => ha z)

end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained

/-! RetainedRows2752 §§2–3. Verify exact masks by triangular
equalities rather than signed arithmetic on natural numbers. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

abbrev Mask := Finset (Fin 4)

def strict (s : Mask) := univ.filter fun t : Mask => s ⊂ t

theorem inversion {a b : Mask → ℕ}
    (same : ∀ s, a s + (∑ t ∈ strict s, a t) = b s + ∑ t ∈ strict s, b t) :
    ∀ s, a s = b s := by
  suffices aux : ∀ n : ℕ, ∀ s : Mask, 4 ≤ n + s.card → a s = b s from
    fun s => aux 4 s (by omega)
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro s hs
    have e : ∑ t ∈ strict s, a t = ∑ t ∈ strict s, b t := by
      refine sum_congr rfl fun t ht => ?_
      have lt := card_lt_card (mem_filter.mp ht).2
      have cap : t.card ≤ 4 := by simpa using card_le_univ t
      exact ih (n-1) (by omega) t (by omega)
    exact Nat.add_right_cancel ((same s).trans (by rw [e]))

variable {X : Type} [Fintype X] (miss : X → Mask) (weight : X → ℕ)

def exactCount (s : Mask) := ∑ x, if miss x = s then weight x else 0

def inclusive (s : Mask) := ∑ x, if s ⊆ miss x then weight x else 0

theorem triangular (s : Mask) :
    inclusive miss weight s = exactCount miss weight s +
      ∑ t ∈ strict s, exactCount miss weight t := by
  unfold inclusive exactCount
  rw [sum_comm (s := strict s),← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  rw [sum_ite_eq]
  by_cases h : miss x = s
  · simp [h,strict]
  · have iff : s ⊂ miss x ↔ s ⊆ miss x :=
      ⟨fun g => g.1,fun g => ⟨g,fun f => h (Subset.antisymm f g)⟩⟩
    simp [h,strict,iff]

theorem certified (E : Mask → ℕ)
    (check : ∀ s, inclusive miss weight s = E s + ∑ t ∈ strict s, E t) :
    ∀ s, E s = exactCount miss weight s :=
  inversion fun s => (check s).symm.trans (triangular miss weight s)

end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained

/-! RetainedContact2752 §8. A target column is held fixed throughout
the union recurrence. An additional draw includes its offset, so equal
offsets on different draws are allowed. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

def hist {A : Type} [Fintype A] (m : A → Mask) (s : Mask) :=
  ∑ a, if m a = s then 1 else (0 : ℕ)

def extend (u v : Mask → ℕ) (s : Mask) :=
  ∑ a, ∑ b, if a ∪ b = s then u a * v b else 0

theorem hist_sum {A : Type} [Fintype A] (m : A → Mask) (f : Mask → ℕ) :
    (∑ a, hist m a * f a) = ∑ i, f (m i) := by
  simp only [hist,sum_mul]
  rw [sum_comm]
  simp [ite_mul]

theorem hist_pair {A B : Type} [Fintype A] [Fintype B] (m : A → Mask) (n : B → Mask) :
    hist (fun p : A × B => m p.1 ∪ n p.2) = extend (hist m) (hist n) := by
  funext s
  have e (a : Mask) :
      (∑ b, if a ∪ b = s then hist m a * hist n b else 0) =
      hist m a * ∑ j, if a ∪ n j = s then 1 else 0 := by
    rw [← hist_sum n (fun b => if a ∪ b = s then 1 else 0),mul_sum]
    simp only [mul_ite,mul_one,mul_zero]
  simp only [extend,e,hist_sum]
  rw [hist,Fintype.sum_prod_type]

def repeatHist (v : Mask → ℕ) : ℕ → Mask → ℕ
  | 0 => fun s => if ∅ = s then 1 else 0
  | k+1 => extend v (repeatHist v k)

def collect {A : Type} (m : A → Mask) {k : ℕ} (v : Fin k → A) := univ.biUnion fun i => m (v i)

theorem hist_repeated {A : Type} [Fintype A] (m : A → Mask) (k : ℕ) :
    hist (fun v : Fin k → A => collect m v) = repeatHist (hist m) k := by
  induction k with
  | zero =>
    funext s
    simp [hist,collect,repeatHist]
  | succ k ih =>
    rw [repeatHist,← ih,← hist_pair]
    funext s
    unfold hist
    refine Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (k+1) => A)).symm _ _ ?_
    intro v
    have e : collect m v = m (v 0) ∪ collect m (fun i : Fin k => v i.succ) := by
      ext t
      simp only [collect,mem_biUnion,mem_univ,true_and,mem_union,Fin.exists_fin_succ]
    exact congrArg (fun u : Mask => if u = s then 1 else (0 : ℕ)) e

def successful {T A B : Type} [Fintype T] [Fintype A] [Fintype B]
    (center : T → A → Mask) (extra : T → B → Mask) (h n : ℕ) :=
  ∑ t, extend (repeatHist (hist (center t)) h) (repeatHist (hist (extra t)) n) univ

theorem successful_eq {T A B : Type} [Fintype T] [Fintype A] [Fintype B]
    (center : T → A → Mask) (extra : T → B → Mask) (h n : ℕ) :
    successful center extra h n =
      ∑ t, ∑ p : (Fin h → A) × (Fin n → B),
        if collect (center t) p.1 ∪ collect (extra t) p.2 = univ then 1 else (0 : ℕ) := by
  unfold successful
  apply sum_congr rfl
  intro t _
  rw [← hist_repeated,← hist_repeated,← hist_pair]
  rfl

theorem min_guard {x c : ℚ} (p : Fin 5 → ℚ) (nn : 0 ≤ c) (bare : x ≤ c)
    (columns : x ≤ ∑ i, c * p i) : x ≤ c * min 1 (∑ i, p i) := by
  rw [mul_min_of_nonneg _ _ nn,mul_one, mul_sum]
  exact le_min bare columns

end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained

/-! RetainedRows2752 §§2–3. Directed checks and augmented backwards
actions. The two sides of each bracket are rounded separately. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000

def lower (z d L : ℕ) := d*L ≤ z ∧ z < d*(L+1)
def upper (z d U : ℕ) := z ≤ d*U ∧ d*U < z+d

theorem directed {z d L U : ℕ} (pos : 0 < d) (lo : lower z d L) (hi : upper z d U) :
    (L : ℚ) ≤ (z:ℚ)/d ∧ (z:ℚ)/d ≤ U := by
  rw [le_div_iff₀ (by positivity : (0:ℚ) < d),div_le_iff₀ (by positivity : (0:ℚ) < d),
      mul_comm (L:ℚ),mul_comm (U:ℚ)]
  exact_mod_cast And.intro lo.1 hi.1

variable {S : Type} [Fintype S]

abbrev Vec (S : Type) := S → ℚ
abbrev PairVec (S : Type) := Vec S × Vec S

structure Kernel (S : Type) where
  X : S → S → ℚ
  Y : S → S → ℚ
  x0 : ∀ i j, 0 ≤ X i j
  y0 : ∀ i j, 0 ≤ Y i j

def act (x : S → S → ℚ) (v : Vec S) (i : S) := ∑ j, x i j * v j

def back (k : Kernel S) (v : PairVec S) : PairVec S :=
  (act k.X v.1, act k.X v.2 + act k.Y v.1)

theorem act_mono {x : S → S → ℚ} (h : ∀ i j, 0 ≤ x i j)
    {v w : Vec S} (vw : v ≤ w) : act x v ≤ act x w :=
  fun i => sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (vw j) (h i j)

theorem back_mono (k : Kernel S) : Monotone (back k) :=
  fun _ _ h => ⟨act_mono k.x0 h.1,add_le_add (act_mono k.x0 h.2) (act_mono k.y0 h.1)⟩

def backward (ks : List (Kernel S)) (v : PairVec S) := ks.foldr back v

theorem rounded {T : Type} (layer : T → Kernel S)
    (down up : T → PairVec S → PairVec S)
    (lo : ∀ t v, down t v ≤ back (layer t) v)
    (hi : ∀ t v, back (layer t) v ≤ up t v)
    (ts : List T) {l v u : PairVec S} (lv : l ≤ v) (vu : v ≤ u) :
    ts.foldr down l ≤ backward (ts.map layer) v ∧ backward (ts.map layer) v ≤ ts.foldr up u := by
  induction ts with
  | nil => exact ⟨lv,vu⟩
  | cons t ts ih =>
    exact ⟨(lo t _).trans (back_mono _ ih.1),(back_mono _ ih.2).trans (hi t _)⟩

def dot (a b : Vec S) := ∑ i, a i * b i

def push (v : Vec S) (x : S → S → ℚ) : Vec S := fun j => ∑ i, v i * x i j

def forward (k : Kernel S) (v : PairVec S) : PairVec S :=
  (push v.1 k.X, push v.2 k.X + push v.1 k.Y)

theorem adjoint (x : S → S → ℚ) (v w : Vec S) :
    dot (push v x) w = dot v (act x w) := by
  simp only [dot,push,act,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

def pairCost (v w : PairVec S) := dot v.1 w.2 + dot v.2 w.1

theorem one_change (k : Kernel S) (v w : PairVec S) :
    pairCost (forward k v) w = pairCost v (back k w) := by
  have left (a b c : Vec S) : dot (a+b) c = dot a c + dot b c := by
    simp only [dot,Pi.add_apply,add_mul,sum_add_distrib]
  have right (a b c : Vec S) : dot a (b+c) = dot a b + dot a c := by
    simp only [dot,Pi.add_apply,mul_add,sum_add_distrib]
  simp only [pairCost,forward,back,left,right,adjoint]
  ring

theorem contraction (ks : List (Kernel S)) (v w : PairVec S) :
    pairCost (ks.foldl (fun u k => forward k u) v) w = pairCost v (backward ks w) := by
  induction ks generalizing v with
  | nil => rfl
  | cons k ks ih => rw [List.foldl_cons,ih,one_change]; rfl

theorem bracket_cap {a b U L : ℚ} (outer : a ≤ U) (inner : L ≤ b) :
    a - b ≤ U - L := sub_le_sub outer inner

end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained

/-! RetainedRows2752 §§2,3. Interpret each directed integer test
at the same grid scale on the input and output sides of the cell. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

variable {S : Type} [Fintype S]

def onGrid (b : ℕ) (v : S → ℕ) : Vec S := fun i => (v i : ℚ) / 2^b

def cell (d : ℕ) (B : S → S → ℕ) (i j : S) := (B i j : ℚ) / d

def numerator (B : S → S → ℕ) (v : S → ℕ) (i : S) := ∑ j, B i j * v j

theorem cell_eq (b d : ℕ) (B : S → S → ℕ) (v : S → ℕ) (i : S) :
    act (cell d B) (onGrid b v) i = (numerator B v i : ℚ) / d / 2^b := by
  simp only [act,cell,onGrid,numerator,Nat.cast_sum,Nat.cast_mul,sum_div]
  apply sum_congr rfl
  intro j _
  simp only [div_eq_mul_inv]
  ring

theorem cell_bounds (b d : ℕ) (B : S → S → ℕ) (v l u : S → ℕ)
    (pos : 0 < d) (lo : ∀ i, lower (numerator B v i) d (l i))
    (hi : ∀ i, upper (numerator B v i) d (u i)) :
    onGrid b l ≤ act (cell d B) (onGrid b v) ∧ act (cell d B) (onGrid b v) ≤ onGrid b u := by
  constructor
  · intro i
    rw [cell_eq]
    exact div_le_div_of_nonneg_right (directed pos (lo i) (hi i)).1 (by positivity)
  · intro i
    rw [cell_eq]
    exact div_le_div_of_nonneg_right (directed pos (lo i) (hi i)).2 (by positivity)

theorem terminal (b z d l u : ℕ) (pos : 0 < d)
    (lo : lower (z * 2^b) d l) (hi : upper (z * 2^b) d u) :
    (l:ℚ) / 2^b ≤ (z:ℚ) / d ∧ (z:ℚ) / d ≤ (u:ℚ) / 2^b := by
  have h := directed pos lo hi
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_div_right_comm] at h
  rwa [div_le_iff₀ (by positivity : (0:ℚ) < 2^b), le_div_iff₀ (by positivity : (0:ℚ) < 2^b)]

/-- One normal term and exactly one possible change, with no
division by a plain factor (which may vanish). -/
def altered [DecidableEq S] (s : Finset S) (x y : S → ℚ) :=
  ∑ i ∈ s, y i * ∏ j ∈ s.erase i, x j

omit [Fintype S] in
theorem altered_insert [DecidableEq S] (s : Finset S) (x y : S → ℚ) (i : S) (hi : i ∉ s) :
    altered (insert i s) x y = y i * (∏ j ∈ s, x j) + x i * altered s x y := by
  unfold altered
  rw [sum_insert hi,erase_insert hi,mul_sum]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  have h : i ≠ j := fun eq => hi (eq.symm ▸ hj)
  rw [erase_insert_of_ne h,prod_insert (fun a => hi (mem_of_mem_erase a))]
  ring

end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained

/-! RetainedRows2752 §1. Count indices, including distinct indices
carrying the same ticket. The exit statistic sees only nine blocks,
but the permanent arrival test sees all eleven. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained
open Finset Contacts Paths Batch MiddleBand
open _root_.Alias29.Digest (Ticket)
open _root_.Uniform2752.Spill (hits)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000
attribute [local irreducible] Finset.univ

variable {q : ℕ} (k : Fin 3) (a : Bucket q) (r : Ticket)

def center (t : ℕ) : Finset (Fin q) :=
  univ.filter fun l => (Event.path k (a l)).site t = (Event.path k r).site t

def entrants (b : Fin 11) : Finset (Fin q) :=
  univ.biUnion fun i : Fin 4 => center k a r (4*b.val+i.val+1) \ center k a r (4*b.val+i.val)

theorem edge_eq (b : Fin 11) :
    hits ((MiddleBand.physical k q).edge r b) a = entrants k a r b := by
  ext l
  simp only [hits,MiddleBand.physical,block_arrivals,arrival,entrants,center,mem_filter,
    mem_biUnion,mem_univ,true_and,mem_sdiff]
  simp only [and_comm]

theorem first_eq : hits ((MiddleBand.physical k q).first r) a = center k a r 0 := by
  ext l
  simp only [hits,MiddleBand.physical,center,visit,mem_filter,mem_univ,true_and]

theorem second_eq : hits ((MiddleBand.physical k q).second r) a = center k a r 4 := by
  ext l
  simp only [hits,MiddleBand.physical,center,visit,mem_filter,mem_univ,true_and]

theorem boundary_eq (b : Fin 10) :
    hits ((MiddleBand.physical k q).center r b) a = center k a r (8+4*b.val) := by
  ext l
  simp only [hits,MiddleBand.physical,center,boundary,visit,mem_filter,mem_univ,true_and]

def limits (x y : ℕ) : Prop :=
  (center k a r 0).card ≤ x ∧ (center k a r 4).card ≤ y ∧
  (∀ b : Fin 10, (center k a r (8+4*b.val)).card ≤ 12) ∧
  ∀ b, (entrants k a r b).card ≤ 14

private theorem thresholds (x y : ℕ) :
    (¬ (x+1 ≤ (hits ((MiddleBand.physical k q).first r) a).card ∨
      y+1 ≤ (hits ((MiddleBand.physical k q).second r) a).card ∨
      (∃ b, 13 ≤ (hits ((MiddleBand.physical k q).center r b) a).card) ∨
      ∃ b, 15 ≤ (hits ((MiddleBand.physical k q).edge r b) a).card)) ↔ limits k a r x y := by
  simp only [limits,first_eq,second_eq,boundary_eq,edge_eq,not_or,not_exists,
    Nat.not_le,Nat.lt_succ_iff]

theorem first_filter : MiddleBand.allowed (MiddleBand.physical k q) a r ↔ limits k a r 33 18 :=
  thresholds k a r 33 18

theorem sweep_filter : sweepAllowed (MiddleBand.physical k q) a r ↔ limits k a r 29 15 :=
  thresholds k a r 29 15

theorem keep (E : Bucket q → Ticket → Prop) :
    prob q (fun x y => E x y ∧ MiddleBand.allowed (MiddleBand.physical k q) x y) =
    prob q (fun x y => E x y ∧ limits k x y 33 18) := by
  simp_rw [first_filter]

theorem keep_sweep (E : Bucket q → Ticket → Prop) :
    prob q (fun x y => E x y ∧ sweepAllowed (MiddleBand.physical k q) x y) =
    prob q (fun x y => E x y ∧ limits k x y 29 15) := by
  simp_rw [sweep_filter]

end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained

/-! RetainedContact2752 §9 and RetainedRows2752 §§3–4. Use one tariff
per bracket. The split compares computed quotes at (32,29), never
two physical probabilities. The middle spill stays outside this row. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained
open Finset Contacts Paths Batch MiddleBand
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1100000

def extra (k : Fin 3) (q : ℕ) : Bool := decide (k = 1 ∧ q = 29)

def peakCost (k : Fin 3) (q : ℕ) (J : Finset ℕ) (e : ℕ) : ℚ :=
  W k q * ∑ j ∈ J, prob q (fun a r => deepAt j k q a r ∧ atPeak k false (extra k q) e a r)

def actual (k : Fin 3) (q : ℕ) (J : Finset ℕ) (spill : ℚ) : ℚ :=
  W k q * ((∑ j ∈ J, prob q (fun a r => deepAt j k q a r ∧ MiddleBand.allowed (MiddleBand.physical k q) a r)) + spill)

theorem peak_sum (k : Fin 3) (q : ℕ) (J : Finset ℕ) (spill : ℚ) :
    actual k q J spill =
      (∑ e ∈ endpoints false (extra k q), peakCost k q J e) + W k q * spill := by
  unfold actual peakCost
  rw [date_partition k (extra k q),mul_add,mul_sum]

def newPrice (p : ℕ → ℚ) (k : Fin 3) (q : ℕ) (spill : ℚ) : ℚ :=
  (∑ e ∈ endpoints false (extra k q), p e) + W k q * spill

def common (p : ℕ → ℚ) (k : Fin 3) (q : ℕ) (spill : ℚ) : ℚ :=
  (∑ e ∈ (endpoints false false).erase 5, p e) + W k q * spill

theorem changed (p : ℕ → ℚ) (k : Fin 3) (q : ℕ) (spill : ℚ) (h : k = 1 ∧ q = 29) :
    newPrice p k q spill = common p k q spill + (p 4 + p 5) := by
  have eq : endpoints false true = insert 4 (endpoints false false) := by
    decide +kernel
  have four : 4 ∉ endpoints false false := by simp [endpoints]
  have five : 5 ∈ endpoints false false := by simp [endpoints]
  unfold newPrice common
  rw [show extra k q = true from decide_eq_true h,eq,sum_insert four,
      ← sum_erase_add _ p five]
  ring

structure Quote (k : Fin 3) (q : ℕ) (J : Finset ℕ) (spill target lo left right : ℚ) where
  p : ℕ → ℚ
  endpoint : ∀ e ∈ endpoints false (extra k q), peakCost k q J e ≤ p e
  ordinary : ¬ (k = 1 ∧ q = 29) → newPrice p k q spill ≤ target
  split : k = 1 ∧ q = 29 → ∃ x, common p k q spill + x ≤ target ∧
    lo ≤ x ∧ p 4 ≤ left ∧ p 5 ≤ right

theorem Quote.bound {k : Fin 3} {q : ℕ} {J : Finset ℕ} {s t lo l r g : ℚ}
    (c : Quote k q J s t lo l r) (gain : g ≤ lo - (l+r)) :
    actual k q J s ≤ t - credit g k q := by
  rw [peak_sum]
  refine (add_le_add (sum_le_sum c.endpoint) le_rfl).trans ?_
  change newPrice c.p k q s ≤ _
  rw [credit]
  split
  · rename_i h
    obtain ⟨x,hx,hlo,hl,hr⟩ := c.split h
    rw [changed c.p k q s h]
    exact split_price hx hlo (add_le_add hl hr) gain
  · rw [sub_zero]
    exact c.ordinary (by assumption)

abbrev Early (k : Fin 3) (q : ℕ) :=
  Quote k q (range 26) (spillS (Event.width k) q) (firstOriginal k q)
    (4852425043877/10^6) (2676529055882/10^6) (657643661256/10^6)

abbrev Middle (k : Fin 3) (q : ℕ) :=
  Quote k q (Ico 26 36) 0 (middleOriginal k q)
    (106434115835/10^6) (62654442015/10^6) (14320388608/10^6)

theorem first_row {k : Fin 3} {q : ℕ} (c : Early k q) :
    W k q * ((∑ j ∈ range 26, prob q (fun a r =>
      deepAt j k q a r ∧ MiddleBand.allowed (MiddleBand.physical k q) a r)) + spillS (Event.width k) q) ≤ firstPrice k q :=
  c.bound (g := 1518252) (by norm_num)

theorem middle_row {k : Fin 3} {q : ℕ} (c : Middle k q) :
    W k q * (∑ j ∈ Ico 26 36, prob q (fun a r =>
      deepAt j k q a r ∧ MiddleBand.allowed (MiddleBand.physical k q) a r)) ≤ midPrice k q := by
  simpa only [actual,add_zero,midPrice,revised] using c.bound (g := 29459) (by norm_num)

end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained

/-! RetainedContact2752 §§7–9. Pass from the tag sums to one
bracket, then to the two retained hypotheses of heavy_of_retained.
The positive cover and the finite arithmetic certificates refer to
the same supported branch. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained
open Finset Contacts Paths Batch MiddleBand FirstCover
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

abbrev Words (z : Fin 6) := Fin (z.val+1+1) → Bool

/-- Fixed timeline, owner set and guard data. The price does not
depend on the observed directions once the change has been specified. -/
structure Trial (j : ℕ) where
  v : Front
  price : Change → ℚ
  start : Family 1 v.zero
  origin : start.right = price .normal
  sample : ∀ z : Fin 6, Words z → Family 1 (v.mass z)
  directions : ∀ z w, (sample z w).right = price (readWord (z.val+1) j w)

variable {j : ℕ}

def Trial.age (t : Trial j) (z : Fin 6) :=
  (∑ w, (t.sample z w).left) / (Fintype.card (Words z) : ℚ)

def Trial.bill (t : Trial j) := t.start.left + ∑ z, t.age z

theorem Trial.bound (t : Trial j) (hj : j ≤ 35) : t.bill ≤ mixture t.v j t.price := by
  apply tags t.v hj t.price
  · rw [← t.origin]
    exact normal t.start
  · intro z
    rw [← mul_div_assoc,mul_sum]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply sum_le_sum
    intro w _
    rw [← t.directions z w]
    exact normal _

structure Branch (j : ℕ) (value cap : ℚ) where
  I : Type
  [fin : Fintype I]
  t : I → Trial j
  weight : I → ℚ
  nn : ∀ i, 0 ≤ weight i
  cover : value ≤ ∑ i, weight i * (t i).bill
  outer : ℚ
  inner : ℚ
  expansion : (∑ i, weight i * mixture (t i).v j (t i).price) ≤ outer - inner
  up : ℚ
  down : ℚ
  upper : outer ≤ up
  lower : down ≤ inner
  numeric : up - down ≤ cap

attribute [instance] Branch.fin

theorem Branch.bound {value cap : ℚ} (b : Branch j value cap) (hj : j ≤ 35) :
    value ≤ cap := by
  refine b.cover.trans (le_trans ?_ (b.expansion.trans
    ((bracket_cap b.upper b.lower).trans b.numeric)))
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ((b.t i).bound hj) (b.nn i)

variable {k : Fin 3} {q : ℕ} {J : Finset ℕ}

structure Band (k : Fin 3) (q : ℕ) (J : Finset ℕ) where
  supported : ℕ → Bool → Prop
  value : ℕ → ℕ → Bool → ℚ
  cap : ℕ → ℕ → Bool → ℚ
  split : ∀ e ∈ endpoints false (extra k q), ∀ j ∈ J,
    prob q (fun a r => deepAt j k q a r ∧ atPeak k false (extra k q) e a r) ≤
      ∑ b : Bool, if supported j b then value e j b else 0
  quoted : ∀ e ∈ endpoints false (extra k q), ∀ j ∈ J, ∀ b, supported j b →
    Branch j (value e j b) (cap e j b)

def Band.price (B : Band k q J) (e : ℕ) :=
  W k q * ∑ j ∈ J, ∑ b : Bool, if B.supported j b then B.cap e j b else 0

theorem Band.endpoint (B : Band k q J) (hw : 0 ≤ W k q) (valid : ∀ j ∈ J, j ≤ 35)
    (e : ℕ) (he : e ∈ endpoints false (extra k q)) :
    peakCost k q J e ≤ B.price e := by
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun j hj =>
    (B.split e he j hj).trans (sum_le_sum fun b _ => ?_)) hw
  by_cases h : B.supported j b
  · rw [if_pos h,if_pos h]
    exact (B.quoted e he j hj b h).bound (valid j hj)
  · rw [if_neg h,if_neg h]

def Band.quote (B : Band k q J) (hw : 0 ≤ W k q) (valid : ∀ j ∈ J, j ≤ 35)
    {s t lo l r : ℚ}
    (old : ¬ (k = 1 ∧ q = 29) → newPrice B.price k q s ≤ t)
    (change : k = 1 ∧ q = 29 → ∃ x, common B.price k q s + x ≤ t ∧
      lo ≤ x ∧ B.price 4 ≤ l ∧ B.price 5 ≤ r) :
    Quote k q J s t lo l r :=
  ⟨B.price,B.endpoint hw valid,old,change⟩

end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained
