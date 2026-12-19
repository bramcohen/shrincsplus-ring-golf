import Uniform2754HighSourceOrderedEventOrdRunGas2
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.List.OfFn
/-!
The cyclic run gas and its cut bound (danieljperry-c1).  DRAFT, checked standalone against the OrdRunGas2 text (not built
in the chain).  No `sorry`.  Additive, new names.  No blanket Mathlib import.

* `St`, `lineWt u a i s l` : the weight of one configuration `l : List Bool` of the sites `i, i + 1, ..` given the state `s`
  of the previous site (empty, first of a run, later in a run); `0` if inadmissible.  `Z3st_eq_sum` : each component of
  `Z3` is the sum of `lineWt` over all `2 ^ m` configurations.
* `cycWt u a m l b`, `Zcyc u a m` : the cyclic gas on the `m + 1` sites `0 .. m`, the cut at site `m` (bit `b`), see the
  docstring of `cycWt`.  Runs of length at least two around the cycle, `u` per run, activity `a i` per occupied site.
* `Zcyc_le_cut` : for `0 ≤ u ≤ 1` and `a ≥ 0`,
  `Zcyc u a m ≤ E (Z3 u a m 0) + a m * O2 (Z3 u (update a m 1) (m + 1) 0)`,
  i.e. the cycle is at most the line gas of the sites `0 .. m - 1` with the cut empty, plus the activity of the cut times the
  line gas with the previous site in a run and one virtual occupied site of activity `1` absorbing the free end.
  With `Z3_le` this gives `Zcyc ≤ (1 + a m * th 0 * f m) * Pf f m 0` for a supersolution `(f, th)` on the extended list,
  a bracket of about `1 + a m` at an orphan-only cut (the earlier bracket `1 + th + a th / f` double counted and was
  exactly `2`).  Checked by exhaustive enumeration on random cyclic gases before the proof.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
/-- The state of the previous site: empty, first site of a run, later site of a run. -/
inductive St | E | O1 | O2
  deriving DecidableEq

/-- Weight of one configuration `l` of the sites `i, i+1, ..` given the state of the previous site; `0` if inadmissible
(a run of length one, or a run that is not continued after its first site).  `u` is charged when a run starts. -/
def lineWt (u : ℚ) (a : ℕ → ℚ) : ℕ → St → List Bool → ℚ
  | _, St.E, [] => 1
  | _, St.O1, [] => 0
  | _, St.O2, [] => 1
  | i, s, false :: l => if s = St.O1 then 0 else lineWt u a (i + 1) St.E l
  | i, s, true :: l => (if s = St.E then u else 1) * a i * lineWt u a (i + 1) (if s = St.E then St.O1 else St.O2) l

/-- The component of `Z3` selected by a state. -/
def Z3st (u : ℚ) (a : ℕ → ℚ) (m i : ℕ) : St → ℚ
  | St.E => (Z3 u a m i).1
  | St.O1 => (Z3 u a m i).2.1
  | St.O2 => (Z3 u a m i).2.2

/-- `Z3` is the sum of the configuration weights over all `2 ^ m` configurations of the `m` sites. -/
theorem Z3st_eq_sum (u : ℚ) (a : ℕ → ℚ) :
    ∀ (m i : ℕ) (s : St), Z3st u a m i s = ∑ g : Fin m → Bool, lineWt u a i s (List.ofFn g) := by
  intro m
  induction m with
  | zero =>
    intro i s
    rw [Fintype.sum_unique]
    cases s <;> simp [Z3st, Z3, lineWt]
  | succ m ih =>
    intro i s
    rw [← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
    have e : ∀ (b : Bool) (g : Fin m → Bool),
        List.ofFn ((Fin.consEquiv fun _ => Bool) (b, g)) = b :: List.ofFn g := by
      intro b g
      rw [List.ofFn_succ]
      rfl
    simp only [e]
    have hE := ih (i + 1) St.E
    have hO1 := ih (i + 1) St.O1
    have hO2 := ih (i + 1) St.O2
    simp only [Z3st] at hE hO1 hO2
    cases s <;> simp only [Z3st, Z3, lineWt, reduceCtorEq, ↓reduceIte, Finset.sum_const_zero, add_zero, one_mul]
    · rw [hE, hO1, Finset.mul_sum, add_comm]
    · rw [hO2, Finset.mul_sum]
    · rw [hE, hO2, Finset.mul_sum, add_comm]

#print axioms Z3st_eq_sum

theorem lineWt_nonneg {u : ℚ} {a : ℕ → ℚ} (hu : 0 ≤ u) (ha : ∀ i, 0 ≤ a i) :
    ∀ (l : List Bool) (i : ℕ) (s : St), 0 ≤ lineWt u a i s l := by
  intro l
  induction l with
  | nil => intro i s; cases s <;> simp [lineWt]
  | cons b l ih =>
    intro i s
    cases b
    · simp only [lineWt]
      split_ifs <;> [exact le_rfl; exact ih _ _]
    · simp only [lineWt]
      have h1 : 0 ≤ (if s = St.E then u else 1) := by split_ifs <;> linarith
      exact mul_nonneg (mul_nonneg h1 (ha i)) (ih _ _)

/-- A configuration with the previous site the first of a run weighs at most the same configuration with the previous
site a later site of a run (the second only drops the requirement that the run goes on). -/
theorem lineWt_O1_le_O2 {u : ℚ} {a : ℕ → ℚ} (hu : 0 ≤ u) (ha : ∀ i, 0 ≤ a i) (l : List Bool) (i : ℕ) :
    lineWt u a i St.O1 l ≤ lineWt u a i St.O2 l := by
  cases l with
  | nil => simp [lineWt]
  | cons b l =>
    cases b
    · simp only [lineWt, reduceCtorEq, ↓reduceIte]
      exact lineWt_nonneg hu ha l (i + 1) St.E
    · simp only [lineWt, reduceCtorEq, ↓reduceIte]
      exact le_rfl

/-- An empty site at the end changes nothing. -/
theorem lineWt_append_false (u : ℚ) (a : ℕ → ℚ) :
    ∀ (l : List Bool) (i : ℕ) (s : St), lineWt u a i s (l ++ [false]) = lineWt u a i s l := by
  intro l
  induction l with
  | nil => intro i s; cases s <;> simp [lineWt]
  | cons b l ih =>
    intro i s
    cases b <;> simp only [List.cons_append, lineWt, ih]

/-- The weight depends only on the activities of the sites of the configuration. -/
theorem lineWt_congr (u : ℚ) {a a' : ℕ → ℚ} :
    ∀ (l : List Bool) (i : ℕ) (s : St), (∀ j, i ≤ j → j < i + l.length → a j = a' j) →
      lineWt u a i s l = lineWt u a' i s l := by
  intro l
  induction l with
  | nil => intro i s _; cases s <;> simp [lineWt]
  | cons b l ih =>
    intro i s h
    have h' : ∀ j, i + 1 ≤ j → j < i + 1 + l.length → a j = a' j := fun j h1 h2 => h j (by omega) (by simp; omega)
    cases b
    · simp only [lineWt, ih (i + 1) St.E h']
    · simp only [lineWt, ih (i + 1) _ h', h i le_rfl (by simp)]

/-- THE CYCLIC GAS WITH THE CUT AT THE LAST SITE.  Sites `0, .., m - 1` carry the configuration `l` (length `m`), the
cut site `m` carries `b`.  Cut empty: the line from `0` with the previous site empty.  Cut occupied and site `m - 1`
occupied: the run through the cut continues into site `0` (previous site a later site of a run); the end of the line is
free, expressed by one virtual occupied site of activity `1` after site `m - 1`; the full cycle is one run and costs
`u`.  Cut occupied and site `m - 1` empty: the cut is the first site of its run, which must go on at site `0`, and
costs `u`.  (`l.getLastD false` is the bit of site `m - 1`, `false` for `m = 0`.) -/
def cycWt (u : ℚ) (a : ℕ → ℚ) (m : ℕ) (l : List Bool) : Bool → ℚ
  | false => lineWt u a 0 St.E l
  | true => a m * (if l.getLastD false then
      (if l.all id then u else 1) * lineWt u (Function.update a m 1) 0 St.O2 (l ++ [true])
      else u * lineWt u a 0 St.O1 l)

/-- The partition function of the cyclic gas on `m + 1` sites, the cut at site `m`. -/
def Zcyc (u : ℚ) (a : ℕ → ℚ) (m : ℕ) : ℚ :=
  ∑ g : Fin m → Bool, (cycWt u a m (List.ofFn g) false + cycWt u a m (List.ofFn g) true)

theorem cycWt_true_le {u : ℚ} {a : ℕ → ℚ} (hu : 0 ≤ u) (hu1 : u ≤ 1) (ha : ∀ i, 0 ≤ a i) {m : ℕ}
    (l : List Bool) (hl : l.length = m) :
    cycWt u a m l true ≤ a m * lineWt u (Function.update a m 1) 0 St.O2 (l ++ [l.getLastD false]) := by
  have ha' : ∀ i, 0 ≤ Function.update a m 1 i := by
    intro i
    by_cases h : i = m
    · subst h; simp
    · simp [Function.update_of_ne h, ha i]
  change a m * _ ≤ a m * _
  refine mul_le_mul_of_nonneg_left ?_ (ha m)
  by_cases hlast : l.getLastD false = true
  · simp only [hlast, ↓reduceIte]
    have hw := lineWt_nonneg hu ha' (l ++ [true]) 0 St.O2
    split_ifs
    · nlinarith
    · linarith
  · have hf : l.getLastD false = false := by simpa using hlast
    simp only [hf, Bool.false_eq_true, ↓reduceIte]
    rw [lineWt_append_false, ← lineWt_congr u l 0 St.O2 (a := a) (a' := Function.update a m 1)
      (fun j _ hj => by rw [Function.update_of_ne]; omega)]
    have h1 := lineWt_O1_le_O2 hu ha l 0
    have h2 := lineWt_nonneg hu ha l 0 St.O1
    nlinarith

/-- THE CUT BOUND.  `Zcyc <= E (Z3 m 0) + a m * O2 (Z3 (m + 1) 0 with activity 1 at the virtual site m)`. -/
theorem Zcyc_le_cut {u : ℚ} {a : ℕ → ℚ} (hu : 0 ≤ u) (hu1 : u ≤ 1) (ha : ∀ i, 0 ≤ a i) (m : ℕ) :
    Zcyc u a m ≤ (Z3 u a m 0).1 + a m * (Z3 u (Function.update a m 1) (m + 1) 0).2.2 := by
  have ha' : ∀ i, 0 ≤ Function.update a m 1 i := by
    intro i
    by_cases h : i = m
    · subst h; simp
    · simp [Function.update_of_ne h, ha i]
  unfold Zcyc
  rw [Finset.sum_add_distrib]
  have hE : ∑ g : Fin m → Bool, cycWt u a m (List.ofFn g) false = (Z3 u a m 0).1 := by
    simp only [cycWt]
    have := Z3st_eq_sum u a m 0 St.E
    simpa [Z3st] using this.symm
  rw [hE]
  gcongr
  have hO2 := Z3st_eq_sum u (Function.update a m 1) (m + 1) 0 St.O2
  simp only [Z3st] at hO2
  rw [hO2, ← (Fin.snocEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
  have e : ∀ (b : Bool) (g : Fin m → Bool),
      List.ofFn ((Fin.snocEquiv fun _ => Bool) (b, g)) = List.ofFn g ++ [b] := by
    intro b g
    rw [List.ofFn_succ', List.concat_eq_append]
    simp [Fin.snocEquiv, Fin.snoc_castSucc, Fin.snoc_last]
  simp only [e]
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun g _ => ?_
  have h1 := cycWt_true_le hu hu1 ha (List.ofFn g) (List.length_ofFn)
  have n1 := lineWt_nonneg hu ha' (List.ofFn g ++ [true]) 0 St.O2
  have n2 := lineWt_nonneg hu ha' (List.ofFn g ++ [false]) 0 St.O2
  have hm := ha m
  cases h : (List.ofFn g).getLastD false
  · rw [h] at h1; nlinarith
  · rw [h] at h1; nlinarith

#print axioms lineWt_O1_le_O2
#print axioms Zcyc_le_cut
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
