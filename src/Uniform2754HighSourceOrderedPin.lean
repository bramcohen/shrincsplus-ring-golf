import Uniform2754HighSourceOrderedCollapse
/-!
The pin version of the bucket event and of the census collapse (amine-s1).  DRAFT, UNTESTED (not built).  No `sorry`.  Additive: no accepted file is changed.

A background helper that ends in a pinned status `p l` is pinned for the day set `pd l` (a pin PATTERN: one label, one day set; a Sent pin serving two consecutive days is one label).
The cone covers day `d` iff at least two distinct helpers are pinned for `d`: `pinN pd e d` counts them from the end statuses `e`, so the bucket event stays a function of (resolution vectors, end statuses),
monotone in the product order of `RE` (the end statuses are equal on both sides of `≤`).

* `pinSet`, `pinN` : the day set of a status, and the number of helpers pinned for a day.
* `GfunP` : the bucket integrand; the days with at least two pins leave the set that must be Direct-resolved.  `GfunP_zero` : with no pinned statuses it is `Gfun`.
* `bucketP_dom` : the bucket bound for `GfunP`, from per-index joint domination (`prod_dominates_fn`).
* `accStepP`, `accP`, `dpP`, `dpP_collapse` : the evaluator state is `(union of Direct bits, companion count, per-day pin count capped at 2)`: the state count per `n` is `2^4 * (n + 1) * 3^4`, against `2^4 * (n + 1)` before (factor 81).
* `modelBucketP_collapse` : `modelBucketP = kerEvalP`, exact for any start statuses.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace OrderedChain
open Finset
noncomputable section

/-- The day set a status is pinned for (empty unless pinned). -/
def pinSet (pd : Fin 4 → Finset (Fin 4)) : St → Finset (Fin 4)
  | .p l => pd l
  | _ => ∅

/-- The number of helpers pinned for day `d`. -/
def pinN {q : ℕ} (pd : Fin 4 → Finset (Fin 4)) (e : Fin q → St) (d : Fin 4) : ℕ :=
  ∑ i, if d ∈ pinSet pd (e i) then 1 else 0

/-- The bucket integrand with the cone: days with at least two pinned helpers need no Direct resolver. -/
def GfunP {q : ℕ} (R : Finset (Fin 4)) (pd : Fin 4 → Finset (Fin 4)) (F : (Fin q → St) → ℚ)
    (f : Option (Fin q) → RE) : ℚ :=
  Gfun (R.filter (fun d => ¬ 2 ≤ pinN pd (fun i => (f (some i)).e) d)) F f

theorem GfunP_nonneg {q : ℕ} (R : Finset (Fin 4)) (pd : Fin 4 → Finset (Fin 4)) (F : (Fin q → St) → ℚ)
    (hF0 : ∀ e, 0 ≤ F e) (f : Option (Fin q) → RE) : 0 ≤ GfunP R pd F f :=
  Gfun_nonneg _ F hF0 f

theorem GfunP_mono {q : ℕ} (R : Finset (Fin 4)) (pd : Fin 4 → Finset (Fin 4)) (F : (Fin q → St) → ℚ)
    (hF0 : ∀ e, 0 ≤ F e) (f g : Option (Fin q) → RE) (hfg : ∀ o, f o ≤ g o) :
    GfunP R pd F f ≤ GfunP R pd F g := by
  have hee : (fun i => (f (some i)).e) = (fun i => (g (some i)).e) :=
    funext fun i => (hfg (some i)).2
  unfold GfunP
  rw [hee]
  exact Gfun_mono _ F hF0 f g hfg

/-- **pin = 0 specialisation.**  With no pinned status among the end statuses, `GfunP` is `Gfun`. -/
theorem GfunP_zero {q : ℕ} (R : Finset (Fin 4)) (pd : Fin 4 → Finset (Fin 4)) (F : (Fin q → St) → ℚ)
    (f : Option (Fin q) → RE) (hf : ∀ i l, (f (some i)).e ≠ St.p l) : GfunP R pd F f = Gfun R F f := by
  unfold GfunP
  have h0 : ∀ d, pinN pd (fun i => (f (some i)).e) d = 0 := by
    intro d
    unfold pinN
    refine Finset.sum_eq_zero fun i _ => ?_
    have : pinSet pd (f (some i)).e = ∅ := by
      cases he : (f (some i)).e with
      | p l => exact absurd he (hf i l)
      | _ => rfl
    simp [this]
  have : R.filter (fun d => ¬ 2 ≤ pinN pd (fun i => (f (some i)).e) d) = R := by
    apply Finset.filter_true_of_mem
    intro d _
    rw [h0 d]
    omega
  rw [this]

/-- **Bucket bound with the cone.** -/
theorem bucketP_dom {q : ℕ} (R : Finset (Fin 4)) (pd : Fin 4 → Finset (Fin 4)) (F : (Fin q → St) → ℚ)
    (hF0 : ∀ e, 0 ≤ F e)
    (μ ν : Option (Fin q) → RE → ℚ) (hμ : ∀ o x, 0 ≤ μ o x) (hν : ∀ o x, 0 ≤ ν o x)
    (hd : ∀ o, Dominates (μ o) (ν o)) :
    ∑ f : Option (Fin q) → RE, (∏ o, μ o (f o)) * GfunP R pd F f ≤
    ∑ f : Option (Fin q) → RE, (∏ o, ν o (f o)) * GfunP R pd F f :=
  prod_dominates_fn μ ν hμ hν hd (GfunP R pd F) (GfunP_nonneg R pd F hF0) (GfunP_mono R pd F hF0)

/-- The model bucket kernel with the cone. -/
def modelBucketP {q : ℕ} (Rd : Finset (Fin 4)) (pd : Fin 4 → Finset (Fin 4)) (F : (Fin q → St) → ℚ)
    (C : Res → ℚ) (Rw : Fin q → Pat → Rows) (patW : Pat → ℚ) (s0 : Fin q → St) : ℚ :=
  ∑ f : Option (Fin q) → RE,
    (∏ o, (Option.elim o (coverRE C) (fun i x => ∑ pat, patW pat * modelJ (Rw i pat) pat (s0 i) emptyRes x)) (f o)) *
      GfunP Rd pd F f

/-- The evaluator state: union of Direct bits, companion count, per-day pin count capped at 2. -/
abbrev PAcc := Res × ℕ × (Fin 4 → Fin 3)

def accStepP (pd : Fin 4 → Finset (Fin 4)) (m : PAcc) (x : RE) : PAcc :=
  (fun d => m.1 d || x.r d, m.2.1 + (if x.e = St.c then 1 else 0),
    fun d => ⟨min 2 ((m.2.2 d).val + (if d ∈ pinSet pd x.e then 1 else 0)), by omega⟩)

def accInitP : PAcc := (emptyRes, 0, fun _ => ⟨0, by norm_num⟩)

def accP (pd : Fin 4 → Finset (Fin 4)) {n : ℕ} (f : Fin n → RE) : PAcc :=
  Fin.foldl n (fun m i => accStepP pd m (f i)) accInitP

theorem accP_snoc (pd : Fin 4 → Finset (Fin 4)) {n : ℕ} (f : Fin n → RE) (x : RE) :
    accP pd (Fin.snoc (α := fun _ => RE) f x : Fin (n + 1) → RE) = accStepP pd (accP pd f) x := by
  simp only [accP, Fin.foldl_succ_last, Fin.snoc_castSucc, Fin.snoc_last]

def gridP (n : ℕ) : Finset PAcc := Finset.univ ×ˢ (Finset.range (n + 1) ×ˢ Finset.univ)

def dpP (pd : Fin 4 → Finset (Fin 4)) (L : ℕ → RE → ℚ) : ℕ → PAcc → ℚ
  | 0, m => if m = accInitP then 1 else 0
  | n + 1, m => ∑ x : RE, ∑ m' ∈ gridP n, if accStepP pd m' x = m then dpP pd L n m' * L n x else 0

theorem dpP_collapse (pd : Fin 4 → Finset (Fin 4)) (L : ℕ → RE → ℚ) :
    ∀ (n : ℕ) (φ : PAcc → ℚ),
      ∑ f : Fin n → RE, (∏ i : Fin n, L i.val (f i)) * φ (accP pd f) = ∑ m ∈ gridP n, dpP pd L n m * φ m := by
  intro n
  induction n with
  | zero =>
    intro φ
    have hmem : accInitP ∈ gridP 0 := by simp [gridP, accInitP]
    simp only [dpP, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', if_pos hmem]
    simp [accP, Fin.foldl_zero]
  | succ n ih =>
    intro φ
    have hin : ∀ (x : RE) (m' : PAcc), m' ∈ gridP n →
        ∑ m ∈ gridP (n + 1), (if accStepP pd m' x = m then dpP pd L n m' * L n x else 0) * φ m =
          dpP pd L n m' * L n x * φ (accStepP pd m' x) := by
      intro x m' hm'
      have hmem : accStepP pd m' x ∈ gridP (n + 1) := by
        simp only [gridP, accStepP, Finset.mem_product, Finset.mem_univ, Finset.mem_range, true_and, and_true] at hm' ⊢
        split_ifs <;> omega
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq, if_pos hmem]
    have hR : ∑ m ∈ gridP (n + 1), dpP pd L (n + 1) m * φ m =
        ∑ x : RE, ∑ m' ∈ gridP n, dpP pd L n m' * L n x * φ (accStepP pd m' x) := by
      calc ∑ m ∈ gridP (n + 1), dpP pd L (n + 1) m * φ m
          = ∑ m ∈ gridP (n + 1), ∑ x : RE, ∑ m' ∈ gridP n,
              (if accStepP pd m' x = m then dpP pd L n m' * L n x else 0) * φ m := by
            refine Finset.sum_congr rfl fun m _ => ?_
            simp only [dpP, Finset.sum_mul]
        _ = ∑ x : RE, ∑ m ∈ gridP (n + 1), ∑ m' ∈ gridP n,
              (if accStepP pd m' x = m then dpP pd L n m' * L n x else 0) * φ m := Finset.sum_comm
        _ = ∑ x : RE, ∑ m' ∈ gridP n, ∑ m ∈ gridP (n + 1),
              (if accStepP pd m' x = m then dpP pd L n m' * L n x else 0) * φ m :=
            Finset.sum_congr rfl fun x _ => Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun m' hm' => hin x m' hm'
    have e : ∑ f : Fin (n + 1) → RE, (∏ i : Fin (n + 1), L i.val (f i)) * φ (accP pd f) =
        ∑ p : (Fin n → RE) × RE,
          (∏ i : Fin n, L i.val (p.1 i)) * L n p.2 * φ (accStepP pd (accP pd p.1) p.2) := by
      refine (Fintype.sum_equiv (snocSplit (n := n)).symm
        (fun p : (Fin n → RE) × RE => (∏ i : Fin n, L i.val (p.1 i)) * L n p.2 * φ (accStepP pd (accP pd p.1) p.2))
        (fun f : Fin (n + 1) → RE => (∏ i : Fin (n + 1), L i.val (f i)) * φ (accP pd f)) (fun p => ?_)).symm
      have hs : (snocSplit (n := n)).symm p = Fin.snoc (α := fun _ => RE) p.1 p.2 := by
        simp [snocSplit]
      rw [hs, Fin.prod_univ_castSucc, accP_snoc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.coe_castSucc, Fin.val_last]
    have hx : ∀ x : RE, ∑ g : Fin n → RE, (∏ i : Fin n, L i.val (g i)) * L n x * φ (accStepP pd (accP pd g) x) =
        ∑ m' ∈ gridP n, dpP pd L n m' * L n x * φ (accStepP pd m' x) := by
      intro x
      have := ih (fun m => φ (accStepP pd m x))
      calc ∑ g : Fin n → RE, (∏ i : Fin n, L i.val (g i)) * L n x * φ (accStepP pd (accP pd g) x)
          = L n x * ∑ g : Fin n → RE, (∏ i : Fin n, L i.val (g i)) * φ (accStepP pd (accP pd g) x) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun g _ => by ring
        _ = L n x * ∑ m' ∈ gridP n, dpP pd L n m' * φ (accStepP pd m' x) := by rw [this]
        _ = _ := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun m' _ => by ring
    rw [e, Fintype.sum_prod_type_right, hR]
    exact Finset.sum_congr rfl fun x _ => hx x

theorem accP_fst (pd : Fin 4 → Finset (Fin 4)) : ∀ (n : ℕ) (g : Fin n → RE) (d : Fin 4),
    (accP pd g).1 d = true ↔ ∃ i, (g i).r d = true := by
  intro n
  induction n with
  | zero => intro g d; simp [accP, accInitP, emptyRes, Fin.foldl_zero]
  | succ n ih =>
    intro g d
    obtain ⟨g', x, rfl⟩ : ∃ g' x, g = Fin.snoc (α := fun _ => RE) g' x :=
      ⟨Fin.init g, g (Fin.last n), (Fin.snoc_init_self g).symm⟩
    rw [accP_snoc]
    have hex : (∃ i : Fin (n + 1), ((Fin.snoc (α := fun _ => RE) g' x : Fin (n + 1) → RE) i).r d = true) ↔
        (∃ i : Fin n, (g' i).r d = true) ∨ x.r d = true := by
      constructor
      · rintro ⟨i, hi⟩
        induction i using Fin.lastCases with
        | last => right; simpa using hi
        | cast j => left; exact ⟨j, by simpa using hi⟩
      · rintro (⟨j, hj⟩ | hx)
        · exact ⟨j.castSucc, by simpa using hj⟩
        · exact ⟨Fin.last n, by simpa using hx⟩
    rw [hex, ← ih g' d]
    simp [accStepP]

theorem accP_snd (pd : Fin 4 → Finset (Fin 4)) : ∀ (n : ℕ) (g : Fin n → RE),
    (accP pd g).2.1 = ∑ i, if (g i).e = St.c then 1 else 0 := by
  intro n
  induction n with
  | zero => intro g; simp [accP, accInitP, Fin.foldl_zero]
  | succ n ih =>
    intro g
    obtain ⟨g', x, rfl⟩ : ∃ g' x, g = Fin.snoc (α := fun _ => RE) g' x :=
      ⟨Fin.init g, g (Fin.last n), (Fin.snoc_init_self g).symm⟩
    rw [accP_snoc, Fin.sum_univ_castSucc]
    simp only [accStepP, Fin.snoc_castSucc, Fin.snoc_last, ih]

/-- The capped pin count is the true count capped at 2. -/
theorem accP_pin (pd : Fin 4 → Finset (Fin 4)) : ∀ (n : ℕ) (g : Fin n → RE) (d : Fin 4),
    ((accP pd g).2.2 d).val = min 2 (∑ i, if d ∈ pinSet pd (g i).e then 1 else 0) := by
  intro n
  induction n with
  | zero => intro g d; simp [accP, accInitP, Fin.foldl_zero]
  | succ n ih =>
    intro g d
    obtain ⟨g', x, rfl⟩ : ∃ g' x, g = Fin.snoc (α := fun _ => RE) g' x :=
      ⟨Fin.init g, g (Fin.last n), (Fin.snoc_init_self g).symm⟩
    rw [accP_snoc, Fin.sum_univ_castSucc]
    simp only [accStepP, Fin.snoc_castSucc, Fin.snoc_last, ih]
    split_ifs <;> omega

/-- The evaluator's census kernel with the cone. -/
def kerEvalP {q : ℕ} (Rd : Finset (Fin 4)) (pd : Fin 4 → Finset (Fin 4)) (F' : ℕ → ℚ) (C : Res → ℚ)
    (L : ℕ → RE → ℚ) : ℚ :=
  ∑ x0 : RE, coverRE C x0 * ∑ m ∈ gridP q,
    dpP pd L q m * ((if ∀ d ∈ Rd, x0.r d = true ∨ m.1 d = true ∨ 2 ≤ (m.2.2 d).val then 1 else 0) * F' m.2.1)

/-- **Collapse with the cone.** -/
theorem modelBucketP_collapse {q : ℕ} (Rd : Finset (Fin 4)) (pd : Fin 4 → Finset (Fin 4))
    (F : (Fin q → St) → ℚ) (F' : ℕ → ℚ)
    (hF : ∀ e, F e = F' (countC e)) (C : Res → ℚ) (Rw : Fin q → Pat → Rows) (patW : Pat → ℚ)
    (s0 : Fin q → St) :
    modelBucketP Rd pd F C Rw patW s0 = kerEvalP (q := q) Rd pd F' C (Lh Rw patW s0) := by
  unfold modelBucketP kerEvalP
  have hL : ∀ i : Fin q, Lh Rw patW s0 i.val = fun x => ∑ pat, patW pat * modelJ (Rw i pat) pat (s0 i) emptyRes x := by
    intro i
    funext x
    simp [Lh, i.isLt]
  have step : ∀ f : Option (Fin q) → RE,
      (∏ o, (Option.elim o (coverRE C) (fun i x => ∑ pat, patW pat * modelJ (Rw i pat) pat (s0 i) emptyRes x)) (f o)) *
        GfunP Rd pd F f =
      coverRE C (f none) *
        ((∏ i : Fin q, Lh Rw patW s0 i.val (f (some i))) *
          ((if ∀ d ∈ Rd, (f none).r d = true ∨ (accP pd (fun i => f (some i))).1 d = true ∨
              2 ≤ ((accP pd (fun i => f (some i))).2.2 d).val then 1 else 0) *
            F' (accP pd (fun i => f (some i))).2.1)) := by
    intro f
    rw [Fintype.prod_option]
    simp only [Option.elim_none, Option.elim_some]
    have hprod : ∏ i : Fin q, (fun x => ∑ pat, patW pat * modelJ (Rw i pat) pat (s0 i) emptyRes x) (f (some i)) =
        ∏ i : Fin q, Lh Rw patW s0 i.val (f (some i)) :=
      Finset.prod_congr rfl fun i _ => by rw [hL i]
    have hpin : ∀ d, (2 ≤ ((accP pd (fun i => f (some i))).2.2 d).val ↔
        2 ≤ pinN pd (fun i => (f (some i)).e) d) := by
      intro d
      rw [accP_pin]
      unfold pinN
      try beta_reduce
      try dsimp only
      omega
    have hres : resolvedEvent (Rd.filter (fun d => ¬ 2 ≤ pinN pd (fun i => (f (some i)).e) d)) (fun o => (f o).r) ↔
        ∀ d ∈ Rd, (f none).r d = true ∨ (accP pd (fun i => f (some i))).1 d = true ∨
          2 ≤ ((accP pd (fun i => f (some i))).2.2 d).val := by
      unfold resolvedEvent
      constructor
      · intro h d hd
        by_cases hp : 2 ≤ pinN pd (fun i => (f (some i)).e) d
        · exact Or.inr (Or.inr ((hpin d).mpr hp))
        · obtain ⟨o, ho⟩ := h d (Finset.mem_filter.mpr ⟨hd, hp⟩)
          cases o with
          | none => exact Or.inl ho
          | some i => exact Or.inr (Or.inl ((accP_fst pd q _ d).mpr ⟨i, ho⟩))
      · intro h d hd
        obtain ⟨hd1, hd2⟩ := Finset.mem_filter.mp hd
        rcases h d hd1 with h1 | h1 | h1
        · exact ⟨none, h1⟩
        · obtain ⟨i, hi⟩ := (accP_fst pd q _ d).mp h1
          exact ⟨some i, hi⟩
        · exact absurd ((hpin d).mp h1) hd2
    have hcnt : F (fun i => (f (some i)).e) = F' (accP pd (fun i => f (some i))).2.1 := by
      rw [hF, accP_snd]
      rfl
    unfold GfunP Gfun
    rw [hcnt, hprod]
    by_cases hr : resolvedEvent (Rd.filter (fun d => ¬ 2 ≤ pinN pd (fun i => (f (some i)).e) d)) (fun o => (f o).r)
    · rw [if_pos hr, if_pos (hres.mp hr)]
      ring
    · rw [if_neg hr, if_neg (fun h => hr (hres.mpr h))]
      ring
  have e1 := Fintype.sum_equiv (Equiv.piOptionEquivProd (β := fun _ : Option (Fin q) => RE))
    (fun f : Option (Fin q) → RE =>
      (∏ o, (Option.elim o (coverRE C) (fun i x => ∑ pat, patW pat * modelJ (Rw i pat) pat (s0 i) emptyRes x)) (f o)) *
        GfunP Rd pd F f)
    (fun p : RE × (Fin q → RE) =>
      coverRE C p.1 *
        ((∏ i : Fin q, Lh Rw patW s0 i.val (p.2 i)) *
          ((if ∀ d ∈ Rd, p.1.r d = true ∨ (accP pd p.2).1 d = true ∨ 2 ≤ ((accP pd p.2).2.2 d).val then 1 else 0) *
            F' (accP pd p.2).2.1)))
    (fun f => by
      rw [step f] <;> rfl)
  rw [e1, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x0 _ => ?_
  rw [← dpP_collapse pd (Lh Rw patW s0) q, Finset.mul_sum]

#print axioms bucketP_dom
#print axioms modelBucketP_collapse
end
end OrderedChain
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
