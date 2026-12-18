import Uniform2754HighSourceOrderedBucket
/-!
The census-symmetry collapse of the model bucket kernel (amine-s1), step (c).  DRAFT, UNTESTED (not built).  No `sorry`.

`modelBucket` sums over all joint outcomes `f : Option (Fin q) → RE` (cover = `none`).  The future value depends on the end statuses only through the number of companions, and the event only
through the union of the resolution vectors, so the evaluator runs a forward DP over the helpers on the state `(U, c') : Res × ℕ`:
* `acc g` : the state reached by the helpers `g : Fin n → RE` (`Fin.foldl` of `accStep`, from `accInit`); `acc_snoc` is the one-step law.
* `dp L n` : the evaluator's DP table, `dp 0 = delta at accInit`, `dp (n+1) m = ∑_x ∑_{m' ∈ grid n} [accStep m' x = m] dp n m' * L n x`.
* `dp_collapse` : `∑_{g : Fin n → RE} (∏ i, L i (g i)) * φ (acc g) = ∑_{m ∈ grid n} dp L n m * φ m`, for every `φ` (induction on `n`, `Fin.snoc`).
* `modelBucket_collapse` : `modelBucket = kerEval`, exact for ANY start-status vector `s0` (so the c-companion case `s0 i = companion for i < c, background otherwise` is an instance, see `s0c`).
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace OrderedChain
open Finset
noncomputable section

/-- Add one helper's outcome to the accumulator (union of resolution vectors, companion count). -/
def accStep (m : Res × ℕ) (x : RE) : Res × ℕ :=
  (fun d => m.1 d || x.r d, m.2 + if x.e = St.c then 1 else 0)

def accInit : Res × ℕ := (emptyRes, 0)

/-- The accumulator reached by the helpers `f`. -/
def acc {n : ℕ} (f : Fin n → RE) : Res × ℕ := Fin.foldl n (fun m i => accStep m (f i)) accInit

theorem acc_snoc {n : ℕ} (f : Fin n → RE) (x : RE) :
    acc (Fin.snoc (α := fun _ => RE) f x : Fin (n + 1) → RE) = accStep (acc f) x := by
  simp only [acc, Fin.foldl_succ_last, Fin.snoc_castSucc, Fin.snoc_last]

/-- Split the last helper off. -/
def snocSplit {n : ℕ} : (Fin (n + 1) → RE) ≃ (Fin n → RE) × RE where
  toFun f := (Fin.init f, f (Fin.last n))
  invFun p := Fin.snoc (α := fun _ => RE) p.1 p.2
  left_inv f := Fin.snoc_init_self f
  right_inv p := by ext <;> simp [Fin.init_snoc, Fin.snoc_last]

/-- The DP grid after `n` helpers: any union of resolution vectors, at most `n` companions. -/
def grid (n : ℕ) : Finset (Res × ℕ) := Finset.univ ×ˢ Finset.range (n + 1)

/-- The evaluator's DP table, for the helper laws `L i`. -/
def dp (L : ℕ → RE → ℚ) : ℕ → Res × ℕ → ℚ
  | 0, m => if m = accInit then 1 else 0
  | n + 1, m => ∑ x : RE, ∑ m' ∈ grid n, if accStep m' x = m then dp L n m' * L n x else 0

theorem dp_collapse (L : ℕ → RE → ℚ) :
    ∀ (n : ℕ) (φ : Res × ℕ → ℚ),
      ∑ f : Fin n → RE, (∏ i : Fin n, L i.val (f i)) * φ (acc f) = ∑ m ∈ grid n, dp L n m * φ m := by
  intro n
  induction n with
  | zero =>
    intro φ
    have hmem : accInit ∈ grid 0 := by simp [grid, accInit]
    simp only [dp, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', if_pos hmem]
    simp [acc, Fin.foldl_zero]
  | succ n ih =>
    intro φ
    have hin : ∀ (x : RE) (m' : Res × ℕ), m' ∈ grid n →
        ∑ m ∈ grid (n + 1), (if accStep m' x = m then dp L n m' * L n x else 0) * φ m =
          dp L n m' * L n x * φ (accStep m' x) := by
      intro x m' hm'
      have hmem : accStep m' x ∈ grid (n + 1) := by
        simp only [grid, accStep, Finset.mem_product, Finset.mem_univ, Finset.mem_range, true_and] at hm' ⊢
        split_ifs <;> omega
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq, if_pos hmem]
    have hR : ∑ m ∈ grid (n + 1), dp L (n + 1) m * φ m =
        ∑ x : RE, ∑ m' ∈ grid n, dp L n m' * L n x * φ (accStep m' x) := by
      calc ∑ m ∈ grid (n + 1), dp L (n + 1) m * φ m
          = ∑ m ∈ grid (n + 1), ∑ x : RE, ∑ m' ∈ grid n,
              (if accStep m' x = m then dp L n m' * L n x else 0) * φ m := by
            refine Finset.sum_congr rfl fun m _ => ?_
            simp only [dp, Finset.sum_mul]
        _ = ∑ x : RE, ∑ m ∈ grid (n + 1), ∑ m' ∈ grid n,
              (if accStep m' x = m then dp L n m' * L n x else 0) * φ m := Finset.sum_comm
        _ = ∑ x : RE, ∑ m' ∈ grid n, ∑ m ∈ grid (n + 1),
              (if accStep m' x = m then dp L n m' * L n x else 0) * φ m :=
            Finset.sum_congr rfl fun x _ => Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun m' hm' => hin x m' hm'
    have e : ∑ f : Fin (n + 1) → RE, (∏ i : Fin (n + 1), L i.val (f i)) * φ (acc f) =
        ∑ p : (Fin n → RE) × RE,
          (∏ i : Fin n, L i.val (p.1 i)) * L n p.2 * φ (accStep (acc p.1) p.2) := by
      refine (Fintype.sum_equiv (snocSplit (n := n)).symm
        (fun p : (Fin n → RE) × RE => (∏ i : Fin n, L i.val (p.1 i)) * L n p.2 * φ (accStep (acc p.1) p.2))
        (fun f : Fin (n + 1) → RE => (∏ i : Fin (n + 1), L i.val (f i)) * φ (acc f)) (fun p => ?_)).symm
      have hs : (snocSplit (n := n)).symm p = Fin.snoc (α := fun _ => RE) p.1 p.2 := by
        simp [snocSplit]
      rw [hs, Fin.prod_univ_castSucc, acc_snoc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.coe_castSucc, Fin.val_last]
    have hx : ∀ x : RE, ∑ g : Fin n → RE, (∏ i : Fin n, L i.val (g i)) * L n x * φ (accStep (acc g) x) =
        ∑ m' ∈ grid n, dp L n m' * L n x * φ (accStep m' x) := by
      intro x
      have := ih (fun m => φ (accStep m x))
      calc ∑ g : Fin n → RE, (∏ i : Fin n, L i.val (g i)) * L n x * φ (accStep (acc g) x)
          = L n x * ∑ g : Fin n → RE, (∏ i : Fin n, L i.val (g i)) * φ (accStep (acc g) x) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun g _ => by ring
        _ = L n x * ∑ m' ∈ grid n, dp L n m' * φ (accStep m' x) := by rw [this]
        _ = _ := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun m' _ => by ring
    rw [e, Fintype.sum_prod_type_right, hR]
    exact Finset.sum_congr rfl fun x _ => hx x

/-- Count of companions among the end statuses. -/
def countC {q : ℕ} (e : Fin q → St) : ℕ := ∑ i, if e i = St.c then 1 else 0

theorem acc_snd : ∀ (n : ℕ) (g : Fin n → RE), (acc g).2 = ∑ i, if (g i).e = St.c then 1 else 0 := by
  intro n
  induction n with
  | zero => intro g; simp [acc, accInit, Fin.foldl_zero]
  | succ n ih =>
    intro g
    obtain ⟨g', x, rfl⟩ : ∃ g' x, g = Fin.snoc (α := fun _ => RE) g' x :=
      ⟨Fin.init g, g (Fin.last n), (Fin.snoc_init_self g).symm⟩
    rw [acc_snoc, Fin.sum_univ_castSucc]
    simp only [accStep, Fin.snoc_castSucc, Fin.snoc_last, ih]

theorem acc_fst : ∀ (n : ℕ) (g : Fin n → RE) (d : Fin 4),
    (acc g).1 d = true ↔ ∃ i, (g i).r d = true := by
  intro n
  induction n with
  | zero => intro g d; simp [acc, accInit, emptyRes, Fin.foldl_zero]
  | succ n ih =>
    intro g d
    obtain ⟨g', x, rfl⟩ : ∃ g' x, g = Fin.snoc (α := fun _ => RE) g' x :=
      ⟨Fin.init g, g (Fin.last n), (Fin.snoc_init_self g).symm⟩
    rw [acc_snoc]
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
    simp [accStep]

/-- The helper law of the evaluator, indexed by a natural number (zero outside `Fin q`). -/
def Lh {q : ℕ} (Rw : Fin q → Pat → Rows) (patW : Pat → ℚ) (s0 : Fin q → St) (n : ℕ) (x : RE) : ℚ :=
  if h : n < q then ∑ pat, patW pat * modelJ (Rw ⟨n, h⟩ pat) pat (s0 ⟨n, h⟩) emptyRes x else 0

/-- The evaluator's census kernel: the cover as index `none`, then the forward DP over the helpers. -/
def kerEval {q : ℕ} (Rd : Finset (Fin 4)) (F' : ℕ → ℚ) (C : Res → ℚ) (L : ℕ → RE → ℚ) : ℚ :=
  ∑ x0 : RE, coverRE C x0 * ∑ m ∈ grid q,
    dp L q m * ((if ∀ d ∈ Rd, x0.r d = true ∨ m.1 d = true then 1 else 0) * F' m.2)

/-- **Collapse.**  The model bucket kernel is exactly the evaluator's kernel, for any start-status vector. -/
theorem modelBucket_collapse {q : ℕ} (Rd : Finset (Fin 4)) (F : (Fin q → St) → ℚ) (F' : ℕ → ℚ)
    (hF : ∀ e, F e = F' (countC e)) (C : Res → ℚ) (Rw : Fin q → Pat → Rows) (patW : Pat → ℚ)
    (s0 : Fin q → St) :
    modelBucket Rd F C Rw patW s0 = kerEval (q := q) Rd F' C (Lh Rw patW s0) := by
  unfold modelBucket kerEval
  have hL : ∀ i : Fin q, Lh Rw patW s0 i.val = fun x => ∑ pat, patW pat * modelJ (Rw i pat) pat (s0 i) emptyRes x := by
    intro i
    funext x
    simp [Lh, i.isLt]
  have step : ∀ f : Option (Fin q) → RE,
      (∏ o, (Option.elim o (coverRE C) (fun i x => ∑ pat, patW pat * modelJ (Rw i pat) pat (s0 i) emptyRes x)) (f o)) *
        Gfun Rd F f =
      coverRE C (f none) *
        ((∏ i : Fin q, Lh Rw patW s0 i.val (f (some i))) *
          ((if ∀ d ∈ Rd, (f none).r d = true ∨ (acc (fun i => f (some i))).1 d = true then 1 else 0) *
            F' (acc (fun i => f (some i))).2)) := by
    intro f
    rw [Fintype.prod_option]
    simp only [Option.elim_none, Option.elim_some]
    have hprod : ∏ i : Fin q, (fun x => ∑ pat, patW pat * modelJ (Rw i pat) pat (s0 i) emptyRes x) (f (some i)) =
        ∏ i : Fin q, Lh Rw patW s0 i.val (f (some i)) :=
      Finset.prod_congr rfl fun i _ => by rw [hL i]
    have hres : resolvedEvent Rd (fun o => (f o).r) ↔
        ∀ d ∈ Rd, (f none).r d = true ∨ (acc (fun i => f (some i))).1 d = true := by
      unfold resolvedEvent
      constructor
      · intro h d hd
        obtain ⟨o, ho⟩ := h d hd
        cases o with
        | none => exact Or.inl ho
        | some i => exact Or.inr ((acc_fst q _ d).mpr ⟨i, ho⟩)
      · intro h d hd
        rcases h d hd with h1 | h1
        · exact ⟨none, h1⟩
        · obtain ⟨i, hi⟩ := (acc_fst q _ d).mp h1
          exact ⟨some i, hi⟩
    have hcnt : F (fun i => (f (some i)).e) = F' (acc (fun i => f (some i))).2 := by
      rw [hF, acc_snd]
      rfl
    unfold Gfun
    rw [hcnt, hprod]
    by_cases hr : resolvedEvent Rd (fun o => (f o).r)
    · rw [if_pos hr, if_pos (hres.mp hr)]
      ring
    · rw [if_neg hr, if_neg (fun h => hr (hres.mpr h))]
      ring
  have e1 := Fintype.sum_equiv (Equiv.piOptionEquivProd (β := fun _ : Option (Fin q) => RE))
    (fun f : Option (Fin q) → RE =>
      (∏ o, (Option.elim o (coverRE C) (fun i x => ∑ pat, patW pat * modelJ (Rw i pat) pat (s0 i) emptyRes x)) (f o)) *
        Gfun Rd F f)
    (fun p : RE × (Fin q → RE) =>
      coverRE C p.1 *
        ((∏ i : Fin q, Lh Rw patW s0 i.val (p.2 i)) *
          ((if ∀ d ∈ Rd, p.1.r d = true ∨ (acc p.2).1 d = true then 1 else 0) * F' (acc p.2).2)))
    (fun f => by
      rw [step f] <;> rfl)
  rw [e1, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x0 _ => ?_
  rw [← dp_collapse (Lh Rw patW s0) q, Finset.mul_sum]

/-- Start statuses for `c` companions followed by background helpers. -/
def s0c {q : ℕ} (c : ℕ) : Fin q → St := fun i => if i.val < c then St.c else St.b

#print axioms dp_collapse
#print axioms modelBucket_collapse
end
end OrderedChain
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
