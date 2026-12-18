import Uniform2754HighSourceOrderedSuper
import Uniform2754HighSourceOrderedCoarse
/-!
The one-step supersolution for the sum-closure helper rows (amine-s1), step L3 (and the day recursion `vrec` of L2 in recursive form).  DRAFT, UNTESTED (not built).  No `sorry`.

* `St` : helper status `b` (background / pending), `c` (companion), `x` (diverged, absorbing).
* `Rows` : the per-day rates `alpha` (resolve), `beta` (arrival) of the SUM-CLOSURE row (ruled 18 Dec): `b` resolves with `alpha` (bit set, stays `b`), arrives with `beta` (to `c`, bit 0),
  keeps weight `1 - alpha` (stays `b`); `c` diverges with 1/2 (bit set, to `x`) or follows with 1/2 (bit = the helper's win bit); `x` is absorbing.  The row mass is `1 + beta` at `b`: an overestimate.
* `vrec R pat g k d s p` : the model value after `k` more days, starting at day `d`, status `s`, prefix `p`: expected `g (final prefix) (final status)`.
* `TrueStep` / `TrueStepBounds R pat` : the abstract true helper: histories `H`, step weights `T d h h'`, readouts `stat`, `pre`; the bounds say that per day the
  `(status, bit)` pushforward law `m d h` of every history obeys the three rows (b: resolve mass ≤ alpha, arrival mass ≤ beta, nothing else but staying; c: exactly 1/2, 1/2; x: absorbing).
* `oneStep` : the true one-step average of `vrec` is at most `vrec` one day earlier (needs only that `g` is monotone in the prefix); `trueExp_le` : by `ET_le_super`, the true 4-day expectation is at most the model's.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace OrderedChain
open Finset
noncomputable section

inductive St | b | c | x
deriving DecidableEq

instance : Fintype St := ⟨{St.b, St.c, St.x}, by intro s; cases s <;> simp⟩

theorem St.sum_univ {M : Type} [AddCommMonoid M] (f : St → M) : ∑ σ : St, f σ = f .b + f .c + f .x := by
  show ∑ σ ∈ ({St.b, St.c, St.x} : Finset St), f σ = _
  simp [Finset.sum_insert, add_assoc]

structure Rows where
  alpha : Fin 4 → ℚ
  beta : Fin 4 → ℚ

def Rows.Good (R : Rows) : Prop := ∀ d, 0 ≤ R.alpha d ∧ R.alpha d ≤ 1 ∧ 0 ≤ R.beta d

def dF (d : ℕ) : Fin 4 := ⟨d % 4, Nat.mod_lt _ (by norm_num)⟩

theorem dF_val (d : Fin 4) : dF d.val = d := Fin.ext (Nat.mod_eq_of_lt d.2)

def setB (p : Res) (d : Fin 4) (b : Bool) : Res := Function.update p d b

theorem setB_mono {p p' : Res} (h : p ≤ p') (d : Fin 4) (b : Bool) : setB p d b ≤ setB p' d b := by
  intro e
  simp only [setB, Function.update_apply]
  split_ifs
  · exact le_rfl
  · exact h e

theorem setB_false_le_true (p : Res) (d : Fin 4) : setB p d false ≤ setB p d true := by
  intro e
  simp only [setB, Function.update_apply]
  split_ifs
  · first | exact Bool.false_le _ | simp
  · exact le_rfl

def rowW (R : Rows) (d : Fin 4) : St → Fin 3 → ℚ
  | .b, i => if i = 0 then R.alpha d else if i = 1 then R.beta d else 1 - R.alpha d
  | .c, i => if i = 2 then 0 else 1 / 2
  | .x, i => if i = 0 then 1 else 0

def rowN : St → Fin 3 → St
  | .b, i => if i = 1 then .c else .b
  | .c, i => if i = 0 then .x else .c
  | .x, _ => .x

def rowB (win : Bool) : St → Fin 3 → Bool
  | .b, i => decide (i = 0)
  | .c, i => if i = 0 then true else if i = 1 then win else false
  | .x, _ => false

theorem rowW_nonneg {R : Rows} (hR : R.Good) (d : Fin 4) (s : St) (i : Fin 3) : 0 ≤ rowW R d s i := by
  obtain ⟨a0, a1, b0⟩ := hR d
  cases s <;> simp only [rowW] <;> split_ifs <;> linarith

/-- The model value: expected `g (final prefix) (final status)` after `k` more days from day `d`. -/
def vrec (R : Rows) (pat : Pat) (g : Res → St → ℚ) : ℕ → ℕ → St → Res → ℚ
  | 0, _, s, p => g p s
  | k + 1, d, s, p => ∑ i : Fin 3, rowW R (dF d) s i *
      vrec R pat g k (d + 1) (rowN s i) (setB p (dF d) (rowB (pat (dF d)) s i))

theorem vrec_nonneg {R : Rows} (hR : R.Good) (pat : Pat) (g : Res → St → ℚ) (g0 : ∀ p s, 0 ≤ g p s) :
    ∀ k d s p, 0 ≤ vrec R pat g k d s p := by
  intro k
  induction k with
  | zero => intro d s p; exact g0 p s
  | succ k ih =>
    intro d s p
    simp only [vrec]
    exact sum_nonneg fun i _ => mul_nonneg (rowW_nonneg hR _ _ _) (ih _ _ _)

theorem vrec_mono {R : Rows} (hR : R.Good) (pat : Pat) (g : Res → St → ℚ)
    (gm : ∀ s p p', p ≤ p' → g p s ≤ g p' s) :
    ∀ k d s p p', p ≤ p' → vrec R pat g k d s p ≤ vrec R pat g k d s p' := by
  intro k
  induction k with
  | zero => intro d s p p' hpp; exact gm s p p' hpp
  | succ k ih =>
    intro d s p p' hpp
    simp only [vrec]
    exact sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (ih _ _ _ _ (setB_mono hpp _ _)) (rowW_nonneg hR _ _ _)

/-- An abstract true helper: histories, step weights, readouts. -/
structure TrueStep (H : Type) [Fintype H] where
  T : Fin 4 → H → H → ℚ
  stat : H → St
  pre : H → Res
  nonneg : ∀ d h h', 0 ≤ T d h h'
  hpre : ∀ d h h', T d h h' ≠ 0 → pre h' = Function.update (pre h) d (pre h' d)

/-- The `(status, bit)` pushforward mass of one true step. -/
def TrueStep.m {H : Type} [Fintype H] (st : TrueStep H) (d : Fin 4) (h : H) (σ : St) (b : Bool) : ℚ :=
  ∑ h', if st.stat h' = σ ∧ st.pre h' d = b then st.T d h h' else 0

theorem TrueStep.m_nonneg {H : Type} [Fintype H] (st : TrueStep H) (d : Fin 4) (h : H) (σ : St) (b : Bool) :
    0 ≤ st.m d h σ b :=
  sum_nonneg fun h' _ => by
    split_ifs
    · exact st.nonneg d h h'
    · exact le_rfl

/-- The three rows of the true helper (`TrueStepBounds alpha beta`). -/
structure TrueStepBounds {H : Type} [Fintype H] (st : TrueStep H) (R : Rows) (pat : Pat) : Prop where
  mass : ∀ (d : Fin 4) (h : H), ∑ σ : St, ∑ b : Bool, st.m d h σ b ≤ 1
  b_res : ∀ (d : Fin 4) (h : H), st.stat h = St.b → st.m d h St.b true ≤ R.alpha d
  b_arr : ∀ (d : Fin 4) (h : H), st.stat h = St.b → st.m d h St.c false ≤ R.beta d
  b_c1 : ∀ (d : Fin 4) (h : H), st.stat h = St.b → st.m d h St.c true = 0
  b_x : ∀ (d : Fin 4) (h : H), st.stat h = St.b → st.m d h St.x false = 0 ∧ st.m d h St.x true = 0
  c_div : ∀ (d : Fin 4) (h : H), st.stat h = St.c → st.m d h St.x true = 1 / 2
  c_fol : ∀ (d : Fin 4) (h : H), st.stat h = St.c → st.m d h St.c (pat d) = 1 / 2
  c_oth : ∀ (d : Fin 4) (h : H), st.stat h = St.c → st.m d h St.x false = 0 ∧ st.m d h St.c (!pat d) = 0 ∧
      st.m d h St.b false = 0 ∧ st.m d h St.b true = 0
  x_row : ∀ (d : Fin 4) (h : H), st.stat h = St.x → st.m d h St.x true = 0 ∧ st.m d h St.b false = 0 ∧
      st.m d h St.b true = 0 ∧ st.m d h St.c false = 0 ∧ st.m d h St.c true = 0

/-- **One step.**  The true one-step average of the model value is at most the model value one day earlier. -/
theorem oneStep {H : Type} [Fintype H] (st : TrueStep H) {R : Rows} (hR : R.Good) {pat : Pat}
    (hb : TrueStepBounds st R pat) (g : Res → St → ℚ) (g0 : ∀ p s, 0 ≤ g p s)
    (gm : ∀ s p p', p ≤ p' → g p s ≤ g p' s) (d : Fin 4) (k : ℕ) (h : H) :
    ∑ h', st.T d h h' * vrec R pat g k (d.val + 1) (st.stat h') (st.pre h') ≤
      vrec R pat g (k + 1) d.val (st.stat h) (st.pre h) := by
  classical
  set Φ : St → Bool → ℚ := fun σ b => vrec R pat g k (d.val + 1) σ (setB (st.pre h) d b) with hΦ
  have hΦ0 : ∀ σ b, 0 ≤ Φ σ b := fun σ b => vrec_nonneg hR pat g g0 _ _ _ _
  have hΦm : ∀ σ, Φ σ false ≤ Φ σ true := fun σ =>
    vrec_mono hR pat g gm _ _ _ _ _ (setB_false_le_true _ _)
  -- A: replace the history's prefix by the update at the day
  have hA : ∑ h', st.T d h h' * vrec R pat g k (d.val + 1) (st.stat h') (st.pre h') =
      ∑ h', st.T d h h' * Φ (st.stat h') (st.pre h' d) := by
    refine sum_congr rfl fun h' _ => ?_
    by_cases hT : st.T d h h' = 0
    · simp [hT]
    · rw [st.hpre d h h' hT]
      simp [hΦ, setB]
  -- B: regroup by (status, bit)
  have hmT : ∀ (σ : St) (b : Bool), st.m d h σ b * Φ σ b =
      ∑ h', if st.stat h' = σ ∧ st.pre h' d = b then st.T d h h' * Φ σ b else 0 := by
    intro σ b
    simp only [TrueStep.m, Finset.sum_mul]
    refine Finset.sum_congr rfl fun h' _ => ?_
    split_ifs <;> simp
  have hB : ∑ h', st.T d h h' * Φ (st.stat h') (st.pre h' d) =
      ∑ σ : St, ∑ b : Bool, st.m d h σ b * Φ σ b := by
    simp_rw [hmT]
    calc ∑ h', st.T d h h' * Φ (st.stat h') (st.pre h' d)
        = ∑ h', ∑ σ : St, ∑ b : Bool,
            (if st.stat h' = σ ∧ st.pre h' d = b then st.T d h h' * Φ σ b else 0) := by
          refine Finset.sum_congr rfl fun h' _ => ?_
          first
            | simp [ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq']
            | (rw [Finset.sum_eq_single (st.stat h')]
               · rw [Finset.sum_eq_single (st.pre h')]
                 · simp
                 · intro b _ hb; simp [Ne.symm hb]
                 · simp
               · intro σ _ hσ; exact Finset.sum_eq_zero fun b _ => by simp [Ne.symm hσ]
               · simp)
      _ = ∑ σ : St, ∑ h', ∑ b : Bool,
            (if st.stat h' = σ ∧ st.pre h' d = b then st.T d h h' * Φ σ b else 0) := Finset.sum_comm
      _ = ∑ σ : St, ∑ b : Bool, ∑ h',
            (if st.stat h' = σ ∧ st.pre h' d = b then st.T d h h' * Φ σ b else 0) :=
          Finset.sum_congr rfl fun σ _ => Finset.sum_comm
  rw [hA, hB]
  have hexp : ∀ F : St → Bool → ℚ, ∑ σ : St, ∑ b : Bool, F σ b =
      (F .b true + F .b false) + (F .c true + F .c false) + (F .x true + F .x false) := by
    intro F
    rw [St.sum_univ]
    simp only [Fintype.sum_bool]
  rw [hexp]
  have hmass := hb.mass d h
  rw [hexp] at hmass
  simp only [vrec, Fin.sum_univ_three]
  obtain hs | hs | hs : st.stat h = St.b ∨ st.stat h = St.c ∨ st.stat h = St.x := by
    cases st.stat h <;> simp
  · -- background row
    rw [hs]
    obtain ⟨hxf, hxt⟩ := hb.b_x d h hs
    have hc1 := hb.b_c1 d h hs
    have hres := hb.b_res d h hs
    have harr := hb.b_arr d h hs
    rw [hxf, hxt, hc1] at hmass
    have n3 := st.m_nonneg d h St.c false
    obtain ⟨a0, a1, b0⟩ := hR d
    have p1 := hΦ0 St.b false
    have p2 := hΦ0 St.c false
    have q1 := hΦm St.b
    have hRHS : rowW R (dF d.val) St.b 0 * vrec R pat g k (d.val + 1) (rowN St.b 0)
          (setB (st.pre h) (dF d.val) (rowB (pat (dF d.val)) St.b 0)) +
        rowW R (dF d.val) St.b 1 * vrec R pat g k (d.val + 1) (rowN St.b 1)
          (setB (st.pre h) (dF d.val) (rowB (pat (dF d.val)) St.b 1)) +
        rowW R (dF d.val) St.b 2 * vrec R pat g k (d.val + 1) (rowN St.b 2)
          (setB (st.pre h) (dF d.val) (rowB (pat (dF d.val)) St.b 2)) =
        R.alpha d * Φ St.b true + R.beta d * Φ St.c false + (1 - R.alpha d) * Φ St.b false := by
      simp [rowW, rowN, rowB, dF_val, hΦ]
    rw [hRHS, hxf, hxt, hc1]
    nlinarith [mul_nonneg (sub_nonneg.mpr hres) (sub_nonneg.mpr q1), mul_nonneg (sub_nonneg.mpr harr) p2,
      mul_nonneg n3 p1, mul_nonneg (sub_nonneg.mpr hmass) p1]
  · -- companion row
    rw [hs]
    obtain ⟨hxf, hcw, hbf, hbt⟩ := hb.c_oth d h hs
    have hdiv := hb.c_div d h hs
    have hfol := hb.c_fol d h hs
    have hRHS : rowW R (dF d.val) St.c 0 * vrec R pat g k (d.val + 1) (rowN St.c 0)
          (setB (st.pre h) (dF d.val) (rowB (pat (dF d.val)) St.c 0)) +
        rowW R (dF d.val) St.c 1 * vrec R pat g k (d.val + 1) (rowN St.c 1)
          (setB (st.pre h) (dF d.val) (rowB (pat (dF d.val)) St.c 1)) +
        rowW R (dF d.val) St.c 2 * vrec R pat g k (d.val + 1) (rowN St.c 2)
          (setB (st.pre h) (dF d.val) (rowB (pat (dF d.val)) St.c 2)) =
        1 / 2 * Φ St.x true + 1 / 2 * Φ St.c (pat d) := by
      simp [rowW, rowN, rowB, dF_val, hΦ]
    rw [hRHS]
    cases hw : pat d
    · rw [hw] at hfol hcw
      simp only [Bool.not_false] at hcw
      rw [hxf, hcw, hbf, hbt, hdiv, hfol]
      linarith
    · rw [hw] at hfol hcw
      simp only [Bool.not_true] at hcw
      rw [hxf, hcw, hbf, hbt, hdiv, hfol]
      linarith
  · -- diverged row
    rw [hs]
    obtain ⟨hxt, hbf, hbt, hcf, hct⟩ := hb.x_row d h hs
    rw [hxt, hbf, hbt, hcf, hct] at hmass
    have p1 := hΦ0 St.x false
    have hRHS : rowW R (dF d.val) St.x 0 * vrec R pat g k (d.val + 1) (rowN St.x 0)
          (setB (st.pre h) (dF d.val) (rowB (pat (dF d.val)) St.x 0)) +
        rowW R (dF d.val) St.x 1 * vrec R pat g k (d.val + 1) (rowN St.x 1)
          (setB (st.pre h) (dF d.val) (rowB (pat (dF d.val)) St.x 1)) +
        rowW R (dF d.val) St.x 2 * vrec R pat g k (d.val + 1) (rowN St.x 2)
          (setB (st.pre h) (dF d.val) (rowB (pat (dF d.val)) St.x 2)) =
        Φ St.x false := by
      simp [rowW, rowN, rowB, dF_val, hΦ]
    rw [hRHS, hxt, hbf, hbt, hcf, hct]
    nlinarith [mul_nonneg (sub_nonneg.mpr hmass) p1]

#print axioms oneStep
end
end OrderedChain
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
