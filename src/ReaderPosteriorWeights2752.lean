import Alias29ColumnSaltSwap
import Uniform2752ReaderPositiveDraw

/-! Finite weights of the reader posterior. See ReaderPosteriorStatements2752. -/
namespace Uniform2752.Reader.ConcreteKernel
open Finset ShrincsGolf
open _root_.Alias29.Digest (Answer)
open Short2755.Primary.RootGame.Counter92 (Salt)
open Short2755.Primary.RootGame.Alias29.External.Projection (FibTab Starts start writeStart writeNat start_write)
open Uniform2752.Reader.Prep (Draw)
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option exponentiation.threshold 10000

def unifFiberWt (dec : BitVec 256 → Option Answer) (o : Option Answer)
    (w : BitVec 256) : ℚ :=
  let support := univ.filter (fun v => dec v = o)
  if support.Nonempty then
    if dec w = o then (support.card : ℚ)⁻¹ else 0
  else (Fintype.card (BitVec 256) : ℚ)⁻¹

theorem unifFiberWt_nonneg (dec : BitVec 256 → Option Answer)
    (o : Option Answer) (w : BitVec 256) :
    0 ≤ unifFiberWt dec o w := by
  unfold unifFiberWt
  split
  · split <;> positivity
  · positivity

theorem unifFiberWt_sum_one (dec : BitVec 256 → Option Answer)
    (o : Option Answer) :
    (∑ w : BitVec 256, unifFiberWt dec o w) = 1 := by
  by_cases live : (univ.filter (fun v => dec v = o)).Nonempty
  · simp only [unifFiberWt, if_pos live]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    apply mul_inv_cancel₀
    exact_mod_cast (Finset.card_pos.mpr live).ne'
  · simp only [unifFiberWt, if_neg live, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    apply mul_inv_cancel₀
    exact_mod_cast (Fintype.card_pos (α := BitVec 256)).ne'

/-- The observed-word identity includes the empty decoder fiber. -/
theorem fiber_card_mul_unifFiberWt (dec : BitVec 256 → Option Answer)
    (o : Option Answer) (w : BitVec 256) :
    ((univ.filter fun v => dec v = o).card : ℚ) * unifFiberWt dec o w =
      if dec w = o then 1 else 0 := by
  by_cases hit : dec w = o
  · have live : (univ.filter fun v => dec v = o).Nonempty :=
      ⟨w, mem_filter.mpr ⟨mem_univ _, hit⟩⟩
    simp only [unifFiberWt, if_pos live, if_pos hit]
    apply mul_inv_cancel₀
    exact_mod_cast (Finset.card_pos.mpr live).ne'
  · by_cases live : (univ.filter fun v => dec v = o).Nonempty
    · simp [unifFiberWt, live, hit]
    · have empty : (univ.filter fun v => dec v = o).card = 0 := by
        by_contra nonzero
        exact live (Finset.card_pos.mp (Nat.pos_of_ne_zero nonzero))
      simp [unifFiberWt, hit, live, empty]

def sfWeight (dec : BitVec 256 → Option Answer) (fib : FibTab) : ℚ :=
  ∏ k : (Salt × Message) × Option Answer, unifFiberWt dec k.2 (fib k)

theorem sfWeight_nonneg (dec : BitVec 256 → Option Answer) (fib : FibTab) :
    0 ≤ sfWeight dec fib := by
  exact Finset.prod_nonneg fun k _ => unifFiberWt_nonneg dec k.2 (fib k)

theorem sfWeight_sum_one (dec : BitVec 256 → Option Answer) :
    (∑ fib : FibTab, sfWeight dec fib) = 1 := by
  unfold sfWeight
  rw [← Fintype.prod_sum (fun k : (Salt × Message) × Option Answer =>
    unifFiberWt dec k.2)]
  simp only [unifFiberWt_sum_one, Finset.prod_const_one]

def sfDraw (dec : BitVec 256 → Option Answer) : Draw :=
  Draw.support ⟨sfWeight dec, sfWeight_nonneg dec, sfWeight_sum_one dec⟩

private def posteriorFactor (dec : BitVec 256 → Option Answer)
    (words : Salt × Message → BitVec 256)
    (k : (Salt × Message) × Option Answer) (w : BitVec 256) : ℚ :=
  if k.2 = dec (words k.1) then
    if w = words k.1 then 1 else 0
  else unifFiberWt dec k.2 w

private theorem posteriorFactor_nonneg (dec : BitVec 256 → Option Answer)
    (words : Salt × Message → BitVec 256)
    (k : (Salt × Message) × Option Answer) (w : BitVec 256) :
    0 ≤ posteriorFactor dec words k w := by
  unfold posteriorFactor
  split
  · split <;> positivity
  · exact unifFiberWt_nonneg dec k.2 w

private theorem posteriorFactor_sum_one (dec : BitVec 256 → Option Answer)
    (words : Salt × Message → BitVec 256)
    (k : (Salt × Message) × Option Answer) :
    (∑ w : BitVec 256, posteriorFactor dec words k w) = 1 := by
  by_cases observed : k.2 = dec (words k.1)
  · simp [posteriorFactor, observed, Finset.sum_ite_eq']
  · simp only [posteriorFactor, if_neg observed, unifFiberWt_sum_one]

def posteriorWt (dec : BitVec 256 → Option Answer)
    (words : Salt × Message → BitVec 256) (fib : FibTab) : ℚ :=
  ∏ k : (Salt × Message) × Option Answer, posteriorFactor dec words k (fib k)

theorem posteriorWt_nonneg (dec : BitVec 256 → Option Answer)
    (words : Salt × Message → BitVec 256) (fib : FibTab) :
    0 ≤ posteriorWt dec words fib := by
  exact Finset.prod_nonneg fun k _ => posteriorFactor_nonneg dec words k (fib k)

theorem posteriorWt_sum_one (dec : BitVec 256 → Option Answer)
    (words : Salt × Message → BitVec 256) :
    (∑ fib : FibTab, posteriorWt dec words fib) = 1 := by
  unfold posteriorWt
  rw [← Fintype.prod_sum (posteriorFactor dec words)]
  simp only [posteriorFactor_sum_one, Finset.prod_const_one]

private def rowPosterior (dec : BitVec 256 → Option Answer) (f : Option Answer → BitVec 256)
    (word : BitVec 256) : ℚ :=
  ∏ o : Option Answer, if o = dec word then
    if word = f o then 1 else 0
  else unifFiberWt dec o (f o)

private theorem rowPosterior_sum (dec : BitVec 256 → Option Answer)
    (f : Option Answer → BitVec 256) :
    (∑ word : BitVec 256, rowPosterior dec f word) =
      (Fintype.card (BitVec 256) : ℚ) * ∏ o : Option Answer, unifFiberWt dec o (f o) := by
  let prior (o : Option Answer) := unifFiberWt dec o (f o)
  let rest (o : Option Answer) := ∏ p ∈ univ.erase o, prior p
  let fibre (o : Option Answer) := univ.filter (fun word => dec word = o)
  have atOption (o : Option Answer) (w : BitVec 256) (hw : dec w = o) :
      rowPosterior dec f w = (if w = f o then 1 else 0) * rest o := by
    unfold rowPosterior
    rw [hw, ← Finset.mul_prod_erase _ _ (mem_univ o), if_pos rfl]
    apply congrArg (fun q : ℚ => (if w = f o then 1 else 0) * q)
    refine prod_congr rfl fun p hp => ?_
    exact if_neg (ne_of_mem_erase hp)
  have grouped (o : Option Answer) :
      (∑ w ∈ fibre o, rowPosterior dec f w) =
        ((fibre o).card : ℚ) * (∏ p, prior p) := by
    calc
      _ = ∑ w ∈ fibre o, if w = f o then rest o else 0 := by
        refine sum_congr rfl fun w hw => ?_
        rw [atOption o w (mem_filter.mp hw).2, ite_mul, one_mul, zero_mul]
      _ = (if dec (f o) = o then 1 else 0) * rest o := by
        simp only [sum_ite_eq', fibre, mem_filter, mem_univ, true_and, ite_mul, one_mul, zero_mul]
      _ = _ := by
        rw [← fiber_card_mul_unifFiberWt, mul_assoc]
        exact congrArg (fun q : ℚ => ((fibre o).card : ℚ) * q)
          (Finset.mul_prod_erase univ prior (mem_univ o))
  have cards : (∑ o, (fibre o).card) = Fintype.card (BitVec 256) := by
    have h := Finset.sum_fiberwise (s := (univ : Finset (BitVec 256))) (g := dec)
      (f := fun _ => (1 : ℕ))
    simpa only [fibre, Finset.sum_const, nsmul_eq_mul, mul_one, card_univ] using h
  rw [← Finset.sum_fiberwise (s := univ) (g := dec), show
    (∑ o, ∑ w ∈ fibre o, rowPosterior dec f w) =
      ∑ o, ((fibre o).card : ℚ) * ∏ p, prior p from sum_congr rfl fun o _ => grouped o,
    ← sum_mul, ← Nat.cast_sum, cards]

/-- Averaging over independent observed frame words recovers the candidate prior. -/
theorem posteriorWt_frame_sum (dec : BitVec 256 → Option Answer) (f : FibTab) :
    (∑ words : Salt × Message → BitVec 256, posteriorWt dec words f) =
      (Fintype.card (BitVec 256) : ℚ) ^ Fintype.card (Salt × Message) * sfWeight dec f := by
  have product (words : Salt × Message → BitVec 256) :
      posteriorWt dec words f = ∏ k : Salt × Message, rowPosterior dec (fun o => f (k, o)) (words k) := by
    unfold posteriorWt rowPosterior
    rw [Fintype.prod_prod_type]
    simp only [posteriorFactor, eq_comm]
  simp_rw [product]
  rw [← Fintype.prod_sum (fun k word => rowPosterior dec (fun o => f (k, o)) word)]
  simp_rw [rowPosterior_sum]
  rw [Finset.prod_mul_distrib, Finset.prod_const, card_univ]
  unfold sfWeight
  rw [Fintype.prod_prod_type]

theorem posteriorWt_selected (dec : BitVec 256 → Option Answer)
    (words : Salt × Message → BitVec 256) (f : FibTab)
    (positive : 0 < posteriorWt dec words f) (k : Salt × Message) :
    f (k, dec (words k)) = words k := by
  by_contra miss
  have zero : posteriorFactor dec words (k, dec (words k)) (f (k, dec (words k))) = 0 := by
    simp [posteriorFactor, miss]
  exact (ne_of_gt positive) (Finset.prod_eq_zero (mem_univ (k, dec (words k))) zero)

private def posteriorOptionWt (live : Bool) (dec : BitVec 256 → Option Answer)
    (words : Salt × Message → BitVec 256) : Option FibTab → ℚ
  | none => if live then 0 else 1
  | some fib => if live then posteriorWt dec words fib else 0

private theorem posteriorOptionWt_nonneg (live : Bool) (dec : BitVec 256 → Option Answer)
    (words : Salt × Message → BitVec 256) (fiber : Option FibTab) :
    0 ≤ posteriorOptionWt live dec words fiber := by
  cases live <;> cases fiber <;> simp [posteriorOptionWt, posteriorWt_nonneg]

private theorem posteriorOptionWt_sum_one (live : Bool) (dec : BitVec 256 → Option Answer)
    (words : Salt × Message → BitVec 256) :
    (∑ fiber : Option FibTab, posteriorOptionWt live dec words fiber) = 1 := by
  rw [Fintype.sum_option]
  cases live <;> simp [posteriorOptionWt, posteriorWt_sum_one]

private theorem posterior_factor_pos (dec : BitVec 256 → Option Answer)
    (words : Salt × Message → BitVec 256) (fib : FibTab)
    (positive : 0 < posteriorWt dec words fib) (key : (Salt × Message) × Option Answer) :
    0 < posteriorFactor dec words key (fib key) := by
  by_contra bad
  have zero := le_antisymm (le_of_not_gt bad) (posteriorFactor_nonneg dec words key (fib key))
  have allZero : posteriorWt dec words fib = 0 := by
    unfold posteriorWt
    exact Finset.prod_eq_zero (mem_univ key) zero
  exact (ne_of_gt positive) allZero

/-- A positive posterior payload fixes the fiber value at the observed answer. -/
theorem posteriorWt_observed_word (dec : BitVec 256 → Option Answer)
    (words : Salt × Message → BitVec 256) (fib : FibTab) (rm : Salt × Message)
    (positive : 0 < posteriorWt dec words fib) :
    fib (rm, dec (words rm)) = words rm := by
  by_contra different
  have factorPos := posterior_factor_pos dec words fib positive (rm, dec (words rm))
  simp [posteriorFactor, different] at factorPos

private theorem sfWeight_pos_of_posteriorWt_pos (dec : BitVec 256 → Option Answer)
    (words : Salt × Message → BitVec 256) (fib : FibTab)
    (positive : 0 < posteriorWt dec words fib) : 0 < sfWeight dec fib := by
  unfold sfWeight
  refine Finset.prod_pos fun key _ => ?_
  have factorPos := posterior_factor_pos dec words fib positive key
  by_cases observed : key.2 = dec (words key.1)
  · have atWord : fib key = words key.1 := by
      by_contra different
      simp [posteriorFactor, observed, different] at factorPos
    have hit : dec (fib key) = key.2 := by rw [atWord, ← observed]
    have live : (univ.filter fun v => dec v = key.2).Nonempty :=
      ⟨fib key, mem_filter.mpr ⟨mem_univ _, hit⟩⟩
    simp only [unifFiberWt, if_pos live, if_pos hit]
    apply inv_pos.mpr
    exact_mod_cast (Finset.card_pos.mpr live)
  · simpa [posteriorFactor, observed] using factorPos

private theorem posterior_coordinate_observation_mass
    (dec : BitVec 256 → Option Answer) (fib : FibTab) (rm : Salt × Message)
    (o : Option Answer) :
    (∑ w : BitVec 256, if dec w = o then
      ∏ q : Option Answer, posteriorFactor dec (fun _ => w) (rm, q) (fib (rm, q))
      else 0) =
    (∏ q : Option Answer, unifFiberWt dec q (fib (rm, q))) *
      ((univ.filter fun w => dec w = o).card : ℚ) := by
  let f := fun q : Option Answer => unifFiberWt dec q (fib (rm, q))
  let rest := ∏ q ∈ univ.erase o, f q
  let pinned := fib (rm, o)
  let hit := if dec pinned = o then rest else 0
  have summand (w : BitVec 256) :
      (if dec w = o then
        ∏ q : Option Answer, posteriorFactor dec (fun _ => w) (rm, q) (fib (rm, q))
        else 0) = if w = pinned then hit else 0 := by
    by_cases observed : dec w = o
    · let g := fun q : Option Answer =>
        posteriorFactor dec (fun _ => w) (rm, q) (fib (rm, q))
      have outside : (∏ q ∈ univ.erase o, g q) = rest := by
        refine Finset.prod_congr rfl fun q hq => ?_
        have distinct := (mem_erase.mp hq).1
        simp [g, posteriorFactor, observed, distinct, f]
      have inside : g o = if w = pinned then 1 else 0 := by
        simp [g, posteriorFactor, observed, pinned, eq_comm]
      rw [if_pos observed]
      change (∏ q : Option Answer, g q) = if w = pinned then hit else 0
      rw [← Finset.mul_prod_erase univ g (mem_univ o), inside, outside]
      by_cases eq : w = pinned
      · have atPinned : dec pinned = o := eq ▸ observed
        simp [eq, hit, atPinned]
      · simp [eq]
    · have outcome : w = pinned → ¬ dec pinned = o := by
        rintro rfl
        exact observed
      by_cases eq : w = pinned
      · simp [observed, eq, hit, outcome eq]
      · simp [observed, eq]
  simp_rw [summand]
  rw [Finset.sum_ite_eq', if_pos (mem_univ pinned)]
  change hit = (∏ q : Option Answer, f q) * ((univ.filter fun w => dec w = o).card : ℚ)
  rw [← Finset.mul_prod_erase univ f (mem_univ o), mul_comm (f o) rest, mul_assoc]
  have scale :
      f o * ((univ.filter fun w => dec w = o).card : ℚ) =
        if dec pinned = o then 1 else 0 := by
    rw [mul_comm]
    exact fiber_card_mul_unifFiberWt dec o pinned
  rw [scale]
  by_cases h : dec pinned = o <;> simp [hit, h]

theorem posteriorWt_observation_mass (dec : BitVec 256 → Option Answer)
    (fib : FibTab) (obs : (Salt × Message) → Option Answer) :
    (∑ words : Salt × Message → BitVec 256,
      if (fun rm => dec (words rm)) = obs then posteriorWt dec words fib else 0) =
    sfWeight dec fib *
      ∏ rm : Salt × Message,
        ((univ.filter fun w => dec w = obs rm).card : ℚ) := by
  let g := fun (rm : Salt × Message) (w : BitVec 256) =>
    if dec w = obs rm then
      ∏ q : Option Answer, posteriorFactor dec (fun _ => w) (rm, q) (fib (rm, q))
    else 0
  have factor (words : Salt × Message → BitVec 256) :
      (if (fun rm => dec (words rm)) = obs then posteriorWt dec words fib else 0) =
        ∏ rm : Salt × Message, g rm (words rm) := by
    simp only [g, Finset.prod_ite_zero, mem_univ, forall_true_left, funext_iff,
      posteriorWt, Fintype.prod_prod_type]
  simp_rw [factor]
  rw [← Fintype.prod_sum g]
  simp_rw [show ∀ rm, (∑ w, g rm w) =
      (∏ q : Option Answer, unifFiberWt dec q (fib (rm, q))) *
        ((univ.filter fun w => dec w = obs rm).card : ℚ) from
    fun rm => posterior_coordinate_observation_mass dec fib rm (obs rm)]
  rw [Finset.prod_mul_distrib, ← Fintype.prod_prod_type] <;> rfl

section Product
variable {S A K X : Type} [Fintype S] [Fintype A] [Fintype K] [Fintype X]

def posteriorProductWt (U : S → Bool)
    (dec : S → BitVec 256 → Option Answer)
    (words : Salt × Message → BitVec 256)
    (x : S × A × K × X × Option FibTab) : ℚ :=
  ((Fintype.card S : ℚ) * (Fintype.card A : ℚ) *
    (Fintype.card K : ℚ) * (Fintype.card X : ℚ))⁻¹ *
  posteriorOptionWt (U x.1) (dec x.1) words x.2.2.2.2

def priorProductWt (U : S → Bool) (dec : S → BitVec 256 → Option Answer)
    (x : S × A × K × X × Option FibTab) : ℚ :=
  ((Fintype.card S : ℚ) * (Fintype.card A : ℚ) *
    (Fintype.card K : ℚ) * (Fintype.card X : ℚ))⁻¹ *
  match x.2.2.2.2 with
  | none => if U x.1 then 0 else 1
  | some f => if U x.1 then sfWeight (dec x.1) f else 0

theorem posteriorProductWt_frame_sum (U : S → Bool) (dec : S → BitVec 256 → Option Answer)
    (x : S × A × K × X × Option FibTab) :
    (∑ words : Salt × Message → BitVec 256, posteriorProductWt U dec words x) =
      (Fintype.card (BitVec 256) : ℚ) ^ Fintype.card (Salt × Message) * priorProductWt U dec x := by
  rcases x with ⟨s, a, k, x, option⟩
  unfold posteriorProductWt priorProductWt
  rw [← Finset.mul_sum]
  cases live : U s <;> cases option <;>
    simp [posteriorOptionWt, live, posteriorWt_frame_sum, Fintype.card_fun, Nat.cast_pow] <;> ring

theorem posteriorProductWt_inactive (U : S → Bool) (dec : S → BitVec 256 → Option Answer)
    (words : Salt × Message → BitVec 256) (x : S × A × K × X × Option FibTab)
    (off : U x.1 = false) (positive : 0 < posteriorProductWt U dec words x) :
    x.2.2.2.2 = none := by
  rcases x with ⟨s, a, k, x, o⟩
  cases o
  · rfl
  · simp [posteriorProductWt, posteriorOptionWt, off] at positive

theorem posteriorProductWt_live (U : S → Bool) (dec : S → BitVec 256 → Option Answer)
    (words : Salt × Message → BitVec 256) (x : S × A × K × X × Option FibTab)
    (on : U x.1 = true) (positive : 0 < posteriorProductWt U dec words x) :
    ∃ f, x.2.2.2.2 = some f ∧ ∀ k, f (k, dec x.1 (words k)) = words k := by
  rcases x with ⟨s, a, k, x, o⟩
  cases o with
  | none => simp [posteriorProductWt, posteriorOptionWt, on] at positive
  | some f =>
    refine ⟨f, rfl, posteriorWt_selected (dec s) words f ?_⟩
    by_contra! nonpos
    have scale : 0 ≤ ((Fintype.card S : ℚ) * (Fintype.card A : ℚ) *
      (Fintype.card K : ℚ) * (Fintype.card X : ℚ))⁻¹ := by positivity
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos scale nonpos))
      (by simpa [posteriorProductWt, posteriorOptionWt, on] using positive)

theorem posteriorProductWt_nonneg (U : S → Bool)
    (dec : S → BitVec 256 → Option Answer)
    (words : Salt × Message → BitVec 256)
    (x : S × A × K × X × Option FibTab) :
    0 ≤ posteriorProductWt U dec words x := by
  unfold posteriorProductWt
  exact mul_nonneg (by positivity) (posteriorOptionWt_nonneg _ _ _ _)

theorem posteriorProductWt_some (U : S → Bool)
    (dec : S → BitVec 256 → Option Answer)
    (words : Salt × Message → BitVec 256)
    (seed : S) (salt : A) (key : K) (dummy : X) (fib : FibTab) (live : U seed = true) :
    posteriorProductWt U dec words (seed, salt, key, dummy, some fib) =
      ((Fintype.card S : ℚ) * (Fintype.card A : ℚ) *
        (Fintype.card K : ℚ) * (Fintype.card X : ℚ))⁻¹ *
      posteriorWt (dec seed) words fib := by
  simp only [posteriorProductWt, posteriorOptionWt, live, if_true]

theorem posteriorProductWt_fiber_pos (U : S → Bool)
    (dec : S → BitVec 256 → Option Answer) (words : Salt × Message → BitVec 256)
    (x : S × A × K × X × Option FibTab) (fib : FibTab)
    (live : U x.1 = true) (atFiber : x.2.2.2.2 = some fib)
    (positive : 0 < posteriorProductWt U dec words x) :
    0 < posteriorWt (dec x.1) words fib := by
  have productPos :
      0 < ((Fintype.card S : ℚ) * (Fintype.card A : ℚ) *
        (Fintype.card K : ℚ) * (Fintype.card X : ℚ))⁻¹ *
        posteriorWt (dec x.1) words fib := by
    simpa [posteriorProductWt, posteriorOptionWt, live, atFiber] using positive
  exact pos_of_mul_pos_left productPos (by positivity)

theorem posteriorProductWt_live_fiber (U : S → Bool)
    (dec : S → BitVec 256 → Option Answer)
    (words : Salt × Message → BitVec 256)
    (x : S × A × K × X × Option FibTab)
    (live : U x.1 = true) (positive : 0 < posteriorProductWt U dec words x) :
    ∃ fib, x.2.2.2.2 = some fib ∧ 0 < sfWeight (dec x.1) fib := by
  cases fiber : x.2.2.2.2 with
  | none =>
    simp [posteriorProductWt, posteriorOptionWt, live, fiber] at positive
  | some fib =>
    exact ⟨fib, rfl, sfWeight_pos_of_posteriorWt_pos (dec x.1) words fib
      (posteriorProductWt_fiber_pos U dec words x fib live fiber positive)⟩

variable [Nonempty S] [Nonempty A] [Nonempty K] [Nonempty X]

theorem posteriorProductWt_seed_salt_mass (U : S → Bool)
    (dec : S → BitVec 256 → Option Answer)
    (words : Salt × Message → BitVec 256) (seed : S) (salt : A) :
    (∑ x : K × X × Option FibTab,
      posteriorProductWt U dec words (seed, salt, x.1, x.2.1, x.2.2)) =
      ((Fintype.card S : ℚ) * (Fintype.card A : ℚ))⁻¹ := by
  have hs : (Fintype.card S : ℚ) ≠ 0 := by positivity
  have ha : (Fintype.card A : ℚ) ≠ 0 := by positivity
  have hk : (Fintype.card K : ℚ) ≠ 0 := by positivity
  have hx : (Fintype.card X : ℚ) ≠ 0 := by positivity
  simp_rw [Fintype.sum_prod_type]
  simp only [posteriorProductWt]
  rw [show (∑ fiber : Option FibTab,
      ((Fintype.card S : ℚ) * (Fintype.card A : ℚ) *
        (Fintype.card K : ℚ) * (Fintype.card X : ℚ))⁻¹ *
        posteriorOptionWt (U seed) (dec seed) words fiber) =
      ((Fintype.card S : ℚ) * (Fintype.card A : ℚ) *
        (Fintype.card K : ℚ) * (Fintype.card X : ℚ))⁻¹ by
    rw [← Finset.mul_sum, posteriorOptionWt_sum_one, mul_one]]
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  field_simp [hs, ha, hk, hx] <;> ring

omit [Nonempty K] [Nonempty X] in
private theorem posterior_seed_salt_sum :
    (∑ _ : S, ∑ _ : A, ((Fintype.card S : ℚ) * (Fintype.card A : ℚ))⁻¹) = 1 := by
  have hs : (Fintype.card S : ℚ) ≠ 0 := by positivity
  have ha : (Fintype.card A : ℚ) ≠ 0 := by positivity
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  field_simp [hs, ha] <;> ring

theorem posteriorProductWt_sum_one (U : S → Bool)
    (dec : S → BitVec 256 → Option Answer)
    (words : Salt × Message → BitVec 256) :
    (∑ x : S × A × K × X × Option FibTab,
      posteriorProductWt U dec words x) = 1 := by
  calc
    _ = ∑ seed : S, ∑ salt : A, ∑ x : K × X × Option FibTab,
        posteriorProductWt U dec words (seed, salt, x.1, x.2.1, x.2.2) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun seed _ => ?_
      rw [Fintype.sum_prod_type] <;> rfl
    _ = 1 := by
      simp_rw [posteriorProductWt_seed_salt_mass]
      exact posterior_seed_salt_sum

end Product

private def highWord (k : Fin (2^164)) : BitVec 256 :=
  BitVec.ofNat 256 (k.val * 2^92)

private theorem highWord_div (k : Fin (2^164)) :
    (highWord k).toNat / 2^92 = k.val := by
  have fits : k.val * 2^92 < 2^256 := by have := k.isLt; omega
  unfold highWord
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
  omega

/-- The low 92 bits are fixed and the high 164 bits are free. -/
theorem start_fiber_card (r : Salt) :
    Fintype.card {w : BitVec 256 // start w = r} = 2^164 := by
  let indices : {w : BitVec 256 // start w = r} ≃ Fin (2^164) :=
    { toFun := fun w => ⟨w.val.toNat / 2^92, by have := w.val.isLt; omega⟩
      invFun := fun k => ⟨writeStart (highWord k) r, start_write (highWord k) r⟩
      left_inv := by
        intro w
        apply Subtype.ext
        apply BitVec.eq_of_toNat_eq
        have fits : w.val.toNat / 2^92 < 2^164 := by have := w.val.isLt; omega
        change (writeStart (highWord ⟨w.val.toNat / 2^92, fits⟩) r).toNat = w.val.toNat
        rw [writeNat, highWord_div]
        have low : w.val.toNat % 2^92 = r.val := by
          simpa only [start, ZMod.val_natCast] using congrArg ZMod.val w.property
        omega
      right_inv := by
        intro k
        apply Fin.ext
        change (writeStart (highWord k) r).toNat / 2^92 = k.val
        rw [writeNat, highWord_div]
        have low := ZMod.val_lt r
        omega }
  rw [Fintype.card_congr indices, Fintype.card_fin]

theorem start_table_fiber_fraction (r : Starts) :
    (Fintype.card {salt : Message → BitVec 256 //
      (fun m => start (salt m)) = r} : ℚ) /
      (Fintype.card (Message → BitVec 256) : ℚ) =
      (Fintype.card Starts : ℚ)⁻¹ := by
  let fiber : {salt : Message → BitVec 256 // (fun m => start (salt m)) = r} ≃
      ((m : Message) → {w : BitVec 256 // start w = r m}) :=
    { toFun := fun s m => ⟨s.val m, congrFun s.property m⟩
      invFun := fun w => ⟨fun m => (w m).val, funext fun m => (w m).property⟩
      left_inv := fun s => Subtype.ext (by funext m; rfl)
      right_inv := fun w => funext fun m => Subtype.ext rfl }
  have saltCard : Fintype.card Salt = 2^92 := ZMod.card _
  have base : (2 : ℚ)^164 / 2^256 = ((2 : ℚ)^92)⁻¹ := by norm_num
  rw [Fintype.card_congr fiber, Fintype.card_pi]
  simp only [start_fiber_card, Finset.prod_const, Finset.card_univ,
    Fintype.card_fun, Fintype.card_bitVec, saltCard, Nat.cast_pow, Nat.cast_ofNat]
  rw [← div_pow, base, inv_pow]

#print axioms unifFiberWt_nonneg
#print axioms unifFiberWt_sum_one
#print axioms fiber_card_mul_unifFiberWt
#print axioms start_fiber_card
#print axioms sfWeight_nonneg
#print axioms sfWeight_sum_one
#print axioms sfDraw
#print axioms posteriorWt_nonneg
#print axioms posteriorWt_sum_one
#print axioms posteriorWt_frame_sum
#print axioms posteriorProductWt_frame_sum
#print axioms posteriorProductWt_live
#print axioms posteriorProductWt_inactive
#print axioms posteriorProductWt_nonneg
#print axioms posteriorProductWt_seed_salt_mass
#print axioms posteriorProductWt_sum_one
#print axioms posteriorWt_observation_mass
#print axioms posteriorProductWt_some
#print axioms posteriorProductWt_fiber_pos
#print axioms posteriorWt_observed_word
#print axioms posteriorProductWt_live_fiber
#print axioms start_table_fiber_fraction
end
end Uniform2752.Reader.ConcreteKernel
