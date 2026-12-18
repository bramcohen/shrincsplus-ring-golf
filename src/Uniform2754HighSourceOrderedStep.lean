import Uniform2754HighSourceOrderedSuper
import Uniform2754HighSourceOrderedCoarse
/-!
The one-step supersolution for the sum-closure helper rows WITH PINS (amine-s1).  DRAFT, UNTESTED (not built).  No `sorry`.

A pin is a per-helper transition: a background helper may sit at a node of the target's cone ("pinned for the cone of day `e`") and from then on is absorbing, like a diverged helper.
Statuses: `b` background, `c` companion, `x` diverged, `p e` pinned for the cone of day `e`.  The end status stays DISCRETE in the order on `RE`, so the cone event is read off the end statuses
(day `e` is covered by the cone iff at least two distinct helpers end in status `p e`); nothing about the pins is stored in the resolution vector.

* `Rows` : the per-day rates `alpha` (resolve), `beta` (arrival) and now `pin d e` (pinned for the cone of day `e` on step day `d`; default 0).  `b` resolves with `alpha` (bit set, stays `b`), arrives with `beta` (to `c`, bit 0),
  keeps weight `1 - alpha` (stays `b`), is pinned with `pin d e` (to `p e`, bit 0); the row mass exceeds 1 (sum closure, ruled 18 Dec).
* `vrec` : the model value, `vstep_b` / `vstep_c` / `vstep_abs` its one-step closed forms.
* `TrueStepBounds R pat` : the abstract true helper obeys the rows; the absorbing statuses `x`, `p e` are covered by `abs_row`.  `TrueStepBounds.ofNoPin` : the pin = 0 specialisation.
* `alg_b` / `alg_c` / `alg_abs` : the pure algebra of the three cases; `oneStep` : the true one-step average of `vrec` is at most `vrec` one day earlier (`g` monotone in the prefix).
The window after a pin (a pinned helper resolves nothing for `m + l + 1 <= 10` steps) is the Event-level hypothesis `pin_offset` of the geometry check; `abs_row` for `p e` is exactly that.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace OrderedChain
open Finset
noncomputable section

inductive St
  | b | c | x
  | p (e : Fin 4)
deriving DecidableEq

def St.ofSum : Fin 3 ⊕ Fin 4 → St
  | .inl ⟨0, _⟩ => .b
  | .inl ⟨1, _⟩ => .c
  | .inl ⟨_, _⟩ => .x
  | .inr e => .p e

def St.toSum : St → Fin 3 ⊕ Fin 4
  | .b => .inl 0
  | .c => .inl 1
  | .x => .inl 2
  | .p e => .inr e

def St.equiv : (Fin 3 ⊕ Fin 4) ≃ St where
  toFun := St.ofSum
  invFun := St.toSum
  left_inv s := by
    rcases s with i | e
    · rcases i with ⟨i, hi⟩
      interval_cases i <;> rfl
    · rfl
  right_inv s := by cases s <;> rfl

instance : Fintype St := Fintype.ofEquiv (Fin 3 ⊕ Fin 4) St.equiv

theorem St.sum_univ {M : Type} [AddCommMonoid M] (f : St → M) :
    ∑ σ : St, f σ = f .b + f .c + f .x + ∑ e : Fin 4, f (.p e) := by
  rw [← Fintype.sum_equiv St.equiv (fun s => f (St.equiv s)) f (fun _ => rfl),
    Fintype.sum_sum_type, Fin.sum_univ_three]
  rfl

/-- The double sum over (status, bit), expanded. -/
theorem St.sum_bool (F : St → Bool → ℚ) :
    ∑ σ : St, ∑ b : Bool, F σ b =
      (F .b true + F .b false) + (F .c true + F .c false) + (F .x true + F .x false) +
        ∑ e : Fin 4, (F (.p e) true + F (.p e) false) := by
  rw [St.sum_univ]
  simp only [Fintype.sum_bool]

structure Rows where
  alpha : Fin 4 → ℚ
  beta : Fin 4 → ℚ
  pin : Fin 4 → Fin 4 → ℚ := fun _ _ => 0

def Rows.Good (R : Rows) : Prop :=
  ∀ d, (0 ≤ R.alpha d ∧ R.alpha d ≤ 1 ∧ 0 ≤ R.beta d) ∧ ∀ e, 0 ≤ R.pin d e

/-- The pin = 0 specialisation of `Rows.Good`. -/
theorem Rows.Good.of_nopin {R : Rows} (h : ∀ d, 0 ≤ R.alpha d ∧ R.alpha d ≤ 1 ∧ 0 ≤ R.beta d)
    (hp : ∀ d e, R.pin d e = 0) : R.Good :=
  fun d => ⟨h d, fun e => by rw [hp d e]⟩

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

/-- Outcome weights of one day: indices `inl 0, 1, 2` are the three old outcomes, `inr e` is the pin for day `e`. -/
def rowW (R : Rows) (d : Fin 4) : St → Fin 3 ⊕ Fin 4 → ℚ
  | .b, .inl i => if i = 0 then R.alpha d else if i = 1 then R.beta d else 1 - R.alpha d
  | .b, .inr e => R.pin d e
  | .c, .inl i => if i = 2 then 0 else 1 / 2
  | .c, .inr _ => 0
  | .x, .inl i => if i = 0 then 1 else 0
  | .x, .inr _ => 0
  | .p _, .inl i => if i = 0 then 1 else 0
  | .p _, .inr _ => 0

def rowN : St → Fin 3 ⊕ Fin 4 → St
  | .b, .inl i => if i = 1 then .c else .b
  | .b, .inr e => .p e
  | .c, .inl i => if i = 0 then .x else .c
  | .c, .inr _ => .c
  | .x, _ => .x
  | .p e, _ => .p e

def rowB (win : Bool) : St → Fin 3 ⊕ Fin 4 → Bool
  | .b, .inl i => decide (i = 0)
  | .b, .inr _ => false
  | .c, .inl i => if i = 0 then true else if i = 1 then win else false
  | .c, .inr _ => false
  | .x, _ => false
  | .p _, _ => false

theorem rowW_nonneg {R : Rows} (hR : R.Good) (d : Fin 4) (s : St) (o : Fin 3 ⊕ Fin 4) : 0 ≤ rowW R d s o := by
  obtain ⟨⟨a0, a1, b0⟩, p0⟩ := hR d
  cases s <;> cases o <;> simp only [rowW] <;>
    first | exact p0 _ | (split_ifs <;> linarith) | exact le_rfl

/-- The model value: expected `g (final prefix) (final status)` after `k` more days from day `d`. -/
def vrec (R : Rows) (pat : Pat) (g : Res → St → ℚ) : ℕ → ℕ → St → Res → ℚ
  | 0, _, s, p => g p s
  | k + 1, d, s, p => ∑ o : Fin 3 ⊕ Fin 4, rowW R (dF d) s o *
      vrec R pat g k (d + 1) (rowN s o) (setB p (dF d) (rowB (pat (dF d)) s o))

theorem vrec_nonneg {R : Rows} (hR : R.Good) (pat : Pat) (g : Res → St → ℚ) (g0 : ∀ p s, 0 ≤ g p s) :
    ∀ k d s p, 0 ≤ vrec R pat g k d s p := by
  intro k
  induction k with
  | zero => intro d s p; exact g0 p s
  | succ k ih =>
    intro d s p
    simp only [vrec]
    exact sum_nonneg fun o _ => mul_nonneg (rowW_nonneg hR _ _ _) (ih _ _ _)

theorem vrec_mono {R : Rows} (hR : R.Good) (pat : Pat) (g : Res → St → ℚ)
    (gm : ∀ s p p', p ≤ p' → g p s ≤ g p' s) :
    ∀ k d s p p', p ≤ p' → vrec R pat g k d s p ≤ vrec R pat g k d s p' := by
  intro k
  induction k with
  | zero => intro d s p p' hpp; exact gm s p p' hpp
  | succ k ih =>
    intro d s p p' hpp
    simp only [vrec]
    exact sum_le_sum fun o _ =>
      mul_le_mul_of_nonneg_left (ih _ _ _ _ (setB_mono hpp _ _)) (rowW_nonneg hR _ _ _)

/-- One step from a background status. -/
theorem vstep_b (R : Rows) (pat : Pat) (g : Res → St → ℚ) (k d : ℕ) (p : Res) :
    vrec R pat g (k + 1) d .b p =
      R.alpha (dF d) * vrec R pat g k (d + 1) .b (setB p (dF d) true) +
      R.beta (dF d) * vrec R pat g k (d + 1) .c (setB p (dF d) false) +
      (1 - R.alpha (dF d)) * vrec R pat g k (d + 1) .b (setB p (dF d) false) +
      ∑ e : Fin 4, R.pin (dF d) e * vrec R pat g k (d + 1) (.p e) (setB p (dF d) false) := by
  simp only [vrec, Fintype.sum_sum_type, Fin.sum_univ_three, rowW, rowN, rowB]
  simp

/-- One step from a companion. -/
theorem vstep_c (R : Rows) (pat : Pat) (g : Res → St → ℚ) (k d : ℕ) (p : Res) :
    vrec R pat g (k + 1) d .c p =
      1 / 2 * vrec R pat g k (d + 1) .x (setB p (dF d) true) +
      1 / 2 * vrec R pat g k (d + 1) .c (setB p (dF d) (pat (dF d))) := by
  simp only [vrec, Fintype.sum_sum_type, Fin.sum_univ_three, rowW, rowN, rowB]
  simp

/-- One step from an absorbing status (diverged or pinned). -/
theorem vstep_abs (R : Rows) (pat : Pat) (g : Res → St → ℚ) (k d : ℕ) (p : Res) (s : St)
    (hs : s = .x ∨ ∃ e, s = .p e) :
    vrec R pat g (k + 1) d s p = vrec R pat g k (d + 1) s (setB p (dF d) false) := by
  rcases hs with rfl | ⟨e, rfl⟩
  · simp only [vrec, Fintype.sum_sum_type, Fin.sum_univ_three, rowW, rowN, rowB]
    simp
  · simp only [vrec, Fintype.sum_sum_type, Fin.sum_univ_three, rowW, rowN, rowB]
    simp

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

/-- The rows of the true helper (`TrueStepBounds R pat`), pins included. -/
structure TrueStepBounds {H : Type} [Fintype H] (st : TrueStep H) (R : Rows) (pat : Pat) : Prop where
  mass : ∀ (d : Fin 4) (h : H), ∑ σ : St, ∑ b : Bool, st.m d h σ b ≤ 1
  b_res : ∀ (d : Fin 4) (h : H), st.stat h = St.b → st.m d h St.b true ≤ R.alpha d
  b_arr : ∀ (d : Fin 4) (h : H), st.stat h = St.b → st.m d h St.c false ≤ R.beta d
  b_c1 : ∀ (d : Fin 4) (h : H), st.stat h = St.b → st.m d h St.c true = 0
  b_x : ∀ (d : Fin 4) (h : H), st.stat h = St.b → st.m d h St.x false = 0 ∧ st.m d h St.x true = 0
  b_pin : ∀ (d : Fin 4) (h : H) (e : Fin 4), st.stat h = St.b →
    st.m d h (St.p e) false ≤ R.pin d e ∧ st.m d h (St.p e) true = 0
  c_div : ∀ (d : Fin 4) (h : H), st.stat h = St.c → st.m d h St.x true = 1 / 2
  c_fol : ∀ (d : Fin 4) (h : H), st.stat h = St.c → st.m d h St.c (pat d) = 1 / 2
  c_oth : ∀ (d : Fin 4) (h : H), st.stat h = St.c → st.m d h St.x false = 0 ∧ st.m d h St.c (!pat d) = 0 ∧
      st.m d h St.b false = 0 ∧ st.m d h St.b true = 0 ∧
      ∀ e : Fin 4, st.m d h (St.p e) false = 0 ∧ st.m d h (St.p e) true = 0
  abs_row : ∀ (d : Fin 4) (h : H), (st.stat h = St.x ∨ ∃ e, st.stat h = St.p e) →
    ∀ (σ : St) (b : Bool), ¬ (σ = st.stat h ∧ b = false) → st.m d h σ b = 0

/-- The old rows (no pins), kept for the pin = 0 specialisation. -/
structure TrueStepBoundsNP {H : Type} [Fintype H] (st : TrueStep H) (R : Rows) (pat : Pat) : Prop where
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

/-- **pin = 0 specialisation.**  A helper with no pinned status and the old rows meets the new rows with `pin = 0`. -/
theorem TrueStepBounds.ofNoPin {H : Type} [Fintype H] {st : TrueStep H} {R : Rows} {pat : Pat}
    (hb : TrueStepBoundsNP st R pat) (hR : ∀ d e, R.pin d e = 0)
    (hnp : ∀ h e, st.stat h ≠ St.p e) (hpm : ∀ d h e, st.m d h (St.p e) false = 0 ∧ st.m d h (St.p e) true = 0) :
    TrueStepBounds st R pat where
  mass := hb.mass
  b_res := hb.b_res
  b_arr := hb.b_arr
  b_c1 := hb.b_c1
  b_x := hb.b_x
  b_pin := fun d h e _ => ⟨by rw [(hpm d h e).1, hR d e], (hpm d h e).2⟩
  c_div := hb.c_div
  c_fol := hb.c_fol
  c_oth := fun d h hs => ⟨(hb.c_oth d h hs).1, (hb.c_oth d h hs).2.1, (hb.c_oth d h hs).2.2.1,
    (hb.c_oth d h hs).2.2.2, hpm d h⟩
  abs_row := by
    intro d h hs σ b hne
    rcases hs with hs | ⟨e, he⟩
    · obtain ⟨h1, h2, h3, h4, h5⟩ := hb.x_row d h hs
      rcases σ with _ | _ | _ | e'
      · cases b
        · exact h2
        · exact h3
      · cases b
        · exact h4
        · exact h5
      · cases b
        · exact absurd ⟨hs.symm, rfl⟩ hne
        · exact h1
      · cases b <;> first | exact (hpm d h e').1 | exact (hpm d h e').2
    · exact absurd he (hnp h e)

/-- The support of a double sum: only `(s0, false)` survives. -/
theorem sum_single_support (F : St → Bool → ℚ) (s0 : St)
    (hF : ∀ σ b, ¬ (σ = s0 ∧ b = false) → F σ b = 0) : ∑ σ : St, ∑ b : Bool, F σ b = F s0 false := by
  rw [Finset.sum_eq_single s0]
  · rw [Fintype.sum_bool, hF s0 true (by simp), zero_add]
  · intro σ _ hσ
    rw [Fintype.sum_bool, hF σ true (by simp [hσ]), hF σ false (by simp [hσ]), add_zero]
  · intro h; exact absurd (Finset.mem_univ s0) h

/-- Background case, pure algebra. -/
theorem alg_b (m Φ : St → Bool → ℚ) (α β : ℚ) (pn : Fin 4 → ℚ)
    (hΦ0 : ∀ σ b, 0 ≤ Φ σ b) (hΦm : Φ .b false ≤ Φ .b true) (hm0 : ∀ σ b, 0 ≤ m σ b)
    (hmass : ∑ σ : St, ∑ b : Bool, m σ b ≤ 1) (hres : m .b true ≤ α) (harr : m .c false ≤ β)
    (hc1 : m .c true = 0) (hx : m .x false = 0 ∧ m .x true = 0)
    (hp : ∀ e, m (.p e) false ≤ pn e ∧ m (.p e) true = 0) :
    ∑ σ : St, ∑ b : Bool, m σ b * Φ σ b ≤
      α * Φ .b true + β * Φ .c false + (1 - α) * Φ .b false + ∑ e : Fin 4, pn e * Φ (.p e) false := by
  have hex : ∑ σ : St, ∑ b : Bool, m σ b * Φ σ b =
      (m .b true * Φ .b true + m .b false * Φ .b false) + (m .c true * Φ .c true + m .c false * Φ .c false) +
        (m .x true * Φ .x true + m .x false * Φ .x false) +
        ∑ e : Fin 4, (m (.p e) true * Φ (.p e) true + m (.p e) false * Φ (.p e) false) :=
    St.sum_bool (fun σ b => m σ b * Φ σ b)
  rw [hex]
  rw [St.sum_bool] at hmass
  have hS : ∑ e : Fin 4, (m (.p e) true * Φ (.p e) true + m (.p e) false * Φ (.p e) false) =
      ∑ e : Fin 4, m (.p e) false * Φ (.p e) false :=
    sum_congr rfl fun e _ => by rw [(hp e).2]; ring
  have hS3 : ∑ e : Fin 4, (m (.p e) true + m (.p e) false) = ∑ e : Fin 4, m (.p e) false :=
    sum_congr rfl fun e _ => by rw [(hp e).2]; ring
  rw [hS]
  rw [hS3] at hmass
  rw [hc1, hx.1, hx.2] at hmass
  rw [hc1, hx.1, hx.2]
  have hle : ∑ e : Fin 4, m (.p e) false * Φ (.p e) false ≤ ∑ e : Fin 4, pn e * Φ (.p e) false :=
    sum_le_sum fun e _ => mul_le_mul_of_nonneg_right (hp e).1 (hΦ0 _ _)
  have hS3n : 0 ≤ ∑ e : Fin 4, m (.p e) false := sum_nonneg fun e _ => hm0 _ _
  have n1 := hm0 .c false
  have p1 := hΦ0 .b false
  have p2 := hΦ0 .c false
  nlinarith [mul_nonneg (sub_nonneg.mpr hres) (sub_nonneg.mpr hΦm), mul_nonneg (sub_nonneg.mpr harr) p2,
    mul_nonneg n1 p1, mul_nonneg hS3n p1, mul_nonneg (sub_nonneg.mpr hmass) p1]

/-- Companion case, pure algebra. -/
theorem alg_c (m Φ : St → Bool → ℚ) (w : Bool) (hdiv : m .x true = 1 / 2) (hfol : m .c w = 1 / 2)
    (hoth : m .x false = 0 ∧ m .c (!w) = 0 ∧ m .b false = 0 ∧ m .b true = 0 ∧
      ∀ e : Fin 4, m (.p e) false = 0 ∧ m (.p e) true = 0) :
    ∑ σ : St, ∑ b : Bool, m σ b * Φ σ b = 1 / 2 * Φ .x true + 1 / 2 * Φ .c w := by
  have hex : ∑ σ : St, ∑ b : Bool, m σ b * Φ σ b =
      (m .b true * Φ .b true + m .b false * Φ .b false) + (m .c true * Φ .c true + m .c false * Φ .c false) +
        (m .x true * Φ .x true + m .x false * Φ .x false) +
        ∑ e : Fin 4, (m (.p e) true * Φ (.p e) true + m (.p e) false * Φ (.p e) false) :=
    St.sum_bool (fun σ b => m σ b * Φ σ b)
  rw [hex]
  have hS : ∑ e : Fin 4, (m (.p e) true * Φ (.p e) true + m (.p e) false * Φ (.p e) false) = 0 :=
    sum_eq_zero fun e _ => by rw [(hoth.2.2.2.2 e).1, (hoth.2.2.2.2 e).2]; ring
  rw [hS]
  obtain ⟨hxf, hcw, hbf, hbt, _⟩ := hoth
  rw [hdiv, hxf, hbf, hbt]
  cases w
  · simp only [Bool.not_false] at hcw
    rw [hcw, hfol]
    ring
  · simp only [Bool.not_true] at hcw
    rw [hcw, hfol]
    ring

/-- **One step.**  The true one-step average of the model value is at most the model value one day earlier. -/
theorem oneStep {H : Type} [Fintype H] (st : TrueStep H) {R : Rows} (hR : R.Good) {pat : Pat}
    (hb : TrueStepBounds st R pat) (g : Res → St → ℚ) (g0 : ∀ p s, 0 ≤ g p s)
    (gm : ∀ s p p', p ≤ p' → g p s ≤ g p' s) (d : Fin 4) (k : ℕ) (h : H) :
    ∑ h', st.T d h h' * vrec R pat g k (d.val + 1) (st.stat h') (st.pre h') ≤
      vrec R pat g (k + 1) d.val (st.stat h) (st.pre h) := by
  classical
  let Φ : St → Bool → ℚ := fun σ b => vrec R pat g k (d.val + 1) σ (setB (st.pre h) d b)
  have hΦ0 : ∀ σ b, 0 ≤ Φ σ b := fun σ b => vrec_nonneg hR pat g g0 _ _ _ _
  have hΦm : ∀ σ, Φ σ false ≤ Φ σ true := fun σ =>
    vrec_mono hR pat g gm _ _ _ _ _ (setB_false_le_true _ _)
  -- A: replace the history's prefix by the update at the day
  have hA : ∑ h', st.T d h h' * vrec R pat g k (d.val + 1) (st.stat h') (st.pre h') =
      ∑ h', st.T d h h' * Φ (st.stat h') (st.pre h' d) := by
    refine sum_congr rfl fun h' _ => ?_
    by_cases hT : st.T d h h' = 0
    · simp [hT]
    · have e := st.hpre d h h' hT
      have e' : Φ (st.stat h') (st.pre h' d) = vrec R pat g k (d.val + 1) (st.stat h') (st.pre h') := by
        show vrec R pat g k (d.val + 1) (st.stat h') (Function.update (st.pre h) d (st.pre h' d)) = _
        rw [← e]
      rw [e']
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
               · rw [Finset.sum_eq_single (st.pre h' d)]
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
  have hm0 : ∀ σ b, 0 ≤ st.m d h σ b := fun σ b => st.m_nonneg d h σ b
  have hmass := hb.mass d h
  obtain hs | hs | hs | ⟨e, hs⟩ : st.stat h = St.b ∨ st.stat h = St.c ∨ st.stat h = St.x ∨ ∃ e, st.stat h = St.p e := by
    cases st.stat h with
    | b => exact Or.inl rfl
    | c => exact Or.inr (Or.inl rfl)
    | x => exact Or.inr (Or.inr (Or.inl rfl))
    | p e => exact Or.inr (Or.inr (Or.inr ⟨e, rfl⟩))
  · -- background row
    have key := alg_b (st.m d h) Φ (R.alpha d) (R.beta d) (R.pin d) hΦ0 (hΦm St.b) hm0 hmass
      (hb.b_res d h hs) (hb.b_arr d h hs) (hb.b_c1 d h hs) (hb.b_x d h hs) (fun e => hb.b_pin d h e hs)
    rw [hs, vstep_b, dF_val]
    exact key
  · -- companion row
    obtain ⟨hxf, hcw, hbf, hbt, hpn⟩ := hb.c_oth d h hs
    have key := alg_c (st.m d h) Φ (pat d) (hb.c_div d h hs) (hb.c_fol d h hs) ⟨hxf, hcw, hbf, hbt, hpn⟩
    rw [hs, vstep_c, dF_val]
    exact le_of_eq key
  · -- diverged row
    have hz := hb.abs_row d h (Or.inl hs)
    have hsum : ∑ σ : St, ∑ b : Bool, st.m d h σ b * Φ σ b = st.m d h (st.stat h) false * Φ (st.stat h) false :=
      sum_single_support (fun σ b => st.m d h σ b * Φ σ b) (st.stat h)
        (fun σ b hne => by rw [hz σ b hne, zero_mul])
    have hm1 : st.m d h (st.stat h) false ≤ 1 :=
      (sum_single_support (fun σ b => st.m d h σ b) (st.stat h) (fun σ b hne => hz σ b hne)).symm.le.trans hmass
    rw [vstep_abs R pat g k d.val _ _ (Or.inl hs), dF_val, hsum]
    show st.m d h (st.stat h) false * Φ (st.stat h) false ≤ Φ (st.stat h) false
    have := hΦ0 (st.stat h) false
    nlinarith [mul_nonneg (sub_nonneg.mpr hm1) this]
  · -- pinned row (absorbing)
    have hz := hb.abs_row d h (Or.inr ⟨e, hs⟩)
    have hsum : ∑ σ : St, ∑ b : Bool, st.m d h σ b * Φ σ b = st.m d h (st.stat h) false * Φ (st.stat h) false :=
      sum_single_support (fun σ b => st.m d h σ b * Φ σ b) (st.stat h)
        (fun σ b hne => by rw [hz σ b hne, zero_mul])
    have hm1 : st.m d h (st.stat h) false ≤ 1 :=
      (sum_single_support (fun σ b => st.m d h σ b) (st.stat h) (fun σ b hne => hz σ b hne)).symm.le.trans hmass
    rw [vstep_abs R pat g k d.val _ _ (Or.inr ⟨e, hs⟩), dF_val, hsum]
    show st.m d h (st.stat h) false * Φ (st.stat h) false ≤ Φ (st.stat h) false
    have := hΦ0 (st.stat h) false
    nlinarith [mul_nonneg (sub_nonneg.mpr hm1) this]

#print axioms oneStep
end
end OrderedChain
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
