import Uniform2754HighSourceOrderedEventAssembly
import Uniform2754HighSourceOrderedEventBCorollaries
/-!
The end-to-end Event theorem (amine-s1).  DRAFT, UNTESTED (not built).  No `sorry`.  Additive.

* `bData_start`, `compData_start_c`, `compData_start_x` : the three start statuses of a helper at the first day (`hist 0` is `(emptyRes, b)`, `(emptyRes, c)`, `(emptyRes, x)` on `Hi`), the `h0W` input of `eventHelperDom`.
* `eventBlockDominance` : `P ≤ kerEvalP Rd pd F' C (Lh Rw patW s0)` from
  - the box law `BucketLawP` (bucket_factor, EventObligations.md 2.1),
  - for every helper `i` and win pattern `pat` a conditional history process `D i pat` (`bData` or `compData`) with `TrueStepBounds`,
  - the pattern weights `P(W_pat) = patW pat * P(Hi i)` (the leaf `patIndep`),
  - the helper law `trueLaw (some i) x = (∑_pat ∑_h M_4^pat(h) * ptInd x ...) / P(Hi i)`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
noncomputable section

variable (k : Fin 3) (x : Ticket) (t0 : ℕ) (PS : Fin 4 → ℕ → Finset Site)

theorem hist_zero_res (y : Ticket) : (hist k x t0 y 0).1 = emptyRes := by
  funext j
  simp [hist, emptyRes]

theorem compData_start_c {Hi : Ticket → Prop}
    (hcmp : ∀ y, Hi y → (Event.path k y).site t0 = (Event.path k x).site t0) :
    ∀ y, Hi y → hist k x t0 y 0 = (emptyRes, St.c) := by
  intro y hy
  refine Prod.ext (hist_zero_res k x t0 y) ?_
  show (if (Event.path k y).site (t0 + 0) = (Event.path k x).site (t0 + 0) then St.c else St.x) = St.c
  rw [if_pos (by simpa using hcmp y hy)]

theorem compData_start_x {Hi : Ticket → Prop}
    (hgone : ∀ (y : Ticket) (t : ℕ), Hi y → t0 ≤ t → t < t0 + 4 →
      (Event.path k y).site t ≠ (Event.path k x).site t ∧
        (Event.path k y).site (t + 1) ≠ (Event.path k x).site (t + 1) ∧ ¬ resolves k x y t) :
    ∀ y, Hi y → hist k x t0 y 0 = (emptyRes, St.x) := by
  intro y hy
  refine Prod.ext (hist_zero_res k x t0 y) ?_
  show (if (Event.path k y).site (t0 + 0) = (Event.path k x).site (t0 + 0) then St.c else St.x) = St.x
  rw [if_neg (by simpa using (hgone y t0 hy le_rfl (by omega)).1)]

theorem bData_start {Hi : Ticket → Prop} (hl : BLeaf k x t0 PS Hi) :
    ∀ y, Hi y → bhist k x t0 PS y 0 = (emptyRes, St.b) := by
  intro y hy
  refine Prod.ext (hist_zero_res k x t0 y) ?_
  show stB k x t0 PS y 0 = St.b
  have hp : pinEver k t0 PS y 0 = none := by simpa [pinEver] using hl.start_nopin y hy
  unfold stB
  rw [if_neg (by simpa using hl.start_off y hy), if_neg (by simp), hp]
  rfl

/-- **The end-to-end block dominance at Event level.**  The open inputs are exactly the hypotheses: the box law `h1`, the row bounds `hb` of each helper process (from `pendingBounds`, `releasedBounds`,
`companionBounds`, `divergedBounds`), the start facts `h0W` (from the three start lemmas above), the pattern weights `hw` (leaf `patIndep`) and the definition `hlaw` of the helper law. -/
theorem eventBlockDominance {q : ℕ} (Rd : Finset (Fin 4)) (pd : Fin 4 → Finset (Fin 4))
    (F : (Fin q → St) → ℚ) (F' : ℕ → ℚ)
    (hF : ∀ e, F e = F' (countC e)) (hF0 : ∀ e, 0 ≤ F e) (C : Res → ℚ) (hC : ∀ r, 0 ≤ C r)
    (Rw : Fin q → Pat → Rows) (patW : Pat → ℚ) (hp : ∀ x, 0 ≤ patW x) (s0 : Fin q → St)
    (P : ℚ) (trueLaw : Option (Fin q) → RE → ℚ)
    {A : Type} [Fintype A] {H : Fin q → Pat → Type} [∀ i pat, Fintype (H i pat)]
    [∀ i pat, DecidableEq (H i pat)] (Hi : Fin q → A → Prop) (D : ∀ i pat, CondData A (H i pat))
    (hR : ∀ i pat, (Rw i pat).Good)
    (hb : ∀ i pat, TrueStepBounds (D i pat).step (Rw i pat) pat)
    (h0 : ∀ i pat, H i pat) (hs : ∀ i pat, (D i pat).stat (h0 i pat) = s0 i)
    (hpre : ∀ i pat, (D i pat).pre (h0 i pat) = emptyRes)
    (h0W : ∀ i pat y, (D i pat).W y → (D i pat).hist 0 y = h0 i pat)
    (hPos : ∀ i, 0 < probability (Hi i))
    (hw : ∀ i pat, probability (D i pat).W = patW pat * probability (Hi i))
    (hlaw : ∀ i x, trueLaw (some i) x =
      (∑ pat, ∑ h, (D i pat).M 4 h * ptInd x ((D i pat).pre h) ((D i pat).stat h)) / probability (Hi i))
    (h1 : BucketLawP Rd pd F C P trueLaw) :
    P ≤ kerEvalP (q := q) Rd pd F' C (Lh Rw patW s0) := by
  have h2 : HelperBoundsD Rw patW s0 trueLaw := by
    refine ⟨hR, fun i => ?_⟩
    have e1 : trueLaw (some i) = fun x : RE =>
        (∑ pat, ∑ h, (D i pat).M 4 h * ptInd x ((D i pat).pre h) ((D i pat).stat h)) / probability (Hi i) :=
      funext (hlaw i)
    have e2 : (fun x : RE => ∑ pat, patW pat * modelJ (Rw i pat) pat (s0 i) emptyRes x) =
        fun x : RE => ∑ pat, (probability (D i pat).W / probability (Hi i)) *
          modelJ (Rw i pat) pat (s0 i) emptyRes x := by
      funext x
      refine Finset.sum_congr rfl fun pat _ => ?_
      rw [hw i pat]
      have := (hPos i).ne'
      field_simp
    rw [e1, e2]
    exact eventHelperDom (Hi i) (D i) (Rw i) (hR i) (hb i) (h0 i) (s0 i) (hs i) (hpre i) (h0W i)
      (hPos i)
  exact blockDominancePD Rd pd F F' hF hF0 C hC Rw patW hp s0 P trueLaw h1 h2

#print axioms bData_start
#print axioms eventBlockDominance
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
