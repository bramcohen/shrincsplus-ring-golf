import Uniform2754HighSourceOrderedEventBBounds
import Uniform2754HighSourceCensusRate
/-!
The pending and released instances (amine-s1).  DRAFT, UNTESTED (not built).  No `sorry`.

* `bBounds_alias` : `bBounds` with the alias bounds derived from ONE hypothesis `hal` (the site of a helper of `Hi` on a date of the block lies in a finite set `S` with mass at most `P(Hi) * |S| * r t`) and the site sets of resolving / arriving
  (`Sres d`, `Sarr d`, at most two sites each: the leaf `resolveSites`).  The pin sites are `PS e t`.
* `pendingBounds` : `r = rateWide k`, `hal` from `aliasWide` and the independence of `Hi` from the directions (`hind`, leaf `patIndep`).
* `releasedBounds` : `r t = rateAfter (t - s)`, `hal` from `aliasAfter` for `Hi` exposed at the release date `s <= t0`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

variable (k : Fin 3) (x : Ticket) (t0 : ℕ) (PS : Fin 4 → ℕ → Finset Site)

/-- The mass of day `j` being bad: 4 sites at the date `t0 + j`, at most `N j` pin sites (the union over the labels) at the date `t0 + j + 1`. -/
def etaOf (N : ℕ → ℚ) (r : ℕ → ℚ) (j : ℕ) : ℚ :=
  4 * r (t0 + j) + N j * r (t0 + (j + 1))

theorem bBounds_alias {Hi : Ticket → Prop} (hexp : Exposed k t0 Hi) (ht : t0 + 4 < 46) (pat : Pat)
    (Rw : Rows) (hR : Rw.Good) (hl : BLeaf k x t0 PS Hi)
    (hwin : ∀ (y : Ticket) (d : Fin 4), Hi y →
      pat d = decide (Event.digits x (t0 + d.val) ≤ Event.digits y (t0 + d.val)))
    (r : ℕ → ℚ) (hr : ∀ t, 0 ≤ r t)
    (hal : ∀ t, t0 ≤ t → t ≤ t0 + 4 → ∀ S : Finset Site,
      probability (fun y => Hi y ∧ (Event.path k y).site t ∈ S) ≤ probability Hi * (S.card * r t))
    (Sres Sarr : Fin 4 → Finset Site) (hSres : ∀ d, (Sres d).card ≤ 2) (hSarr : ∀ d, (Sarr d).card ≤ 2)
    (hresS : ∀ y, Hi y → ∀ d : Fin 4, resolves k x y (t0 + d.val) → (Event.path k y).site (t0 + d.val) ∈ Sres d)
    (harrS : ∀ y, Hi y → ∀ d : Fin 4, onS k x y (t0 + (d.val + 1)) → (Event.path k y).site (t0 + d.val) ∈ Sarr d)
    (N : ℕ → ℚ) (hN : ∀ j : ℕ, j < 4 →
      ((Finset.univ.biUnion (fun e : Fin 4 => PS e (t0 + (j + 1)))).card : ℚ) ≤ N j)
    (heps : ∀ d : Fin 4, epsB (etaOf t0 N r) d < 1)
    (hα : ∀ d : Fin 4, 2 * r (t0 + d.val) / (1 - epsB (etaOf t0 N r) d) ≤ Rw.alpha d)
    (hβ : ∀ d : Fin 4, 2 * r (t0 + d.val) / (1 - epsB (etaOf t0 N r) d) ≤ Rw.beta d)
    (hπ : ∀ d e : Fin 4, ((PS e (t0 + (d.val + 1))).card : ℚ) * r (t0 + (d.val + 1)) /
      (1 - epsB (etaOf t0 N r) d) ≤ Rw.pin d e) :
    TrueStepBounds (bData k x t0 PS Hi pat).step Rw pat := by
  have hP0 : 0 ≤ probability Hi := probNN _
  refine bBounds k x t0 PS hexp ht pat Rw hR hl hwin (fun d => 2 * r (t0 + d.val))
    (fun d => 2 * r (t0 + d.val)) (fun d e => ((PS e (t0 + (d.val + 1))).card : ℚ) * r (t0 + (d.val + 1)))
    (etaOf t0 N r) (fun d => by have := hr (t0 + d.val); linarith) (fun d => by have := hr (t0 + d.val); linarith)
    (fun d e => mul_nonneg (Nat.cast_nonneg _) (hr _)) ?_ ?_ ?_ ?_ heps hα hβ hπ
  · intro d
    have h1 := hal (t0 + d.val) (by omega) (by have := d.isLt; omega) (Sres d)
    calc probability (fun y => Hi y ∧ resolves k x y (t0 + d.val))
        ≤ probability (fun y => Hi y ∧ (Event.path k y).site (t0 + d.val) ∈ Sres d) :=
          probMono fun y hy => ⟨hy.1, hresS y hy.1 d hy.2⟩
      _ ≤ probability Hi * ((Sres d).card * r (t0 + d.val)) := h1
      _ ≤ probability Hi * (2 * r (t0 + d.val)) := by
          refine mul_le_mul_of_nonneg_left ?_ hP0
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hSres d) (hr _)
  · intro d
    have h1 := hal (t0 + d.val) (by omega) (by have := d.isLt; omega) (Sarr d)
    calc probability (fun y => Hi y ∧ onS k x y (t0 + (d.val + 1)))
        ≤ probability (fun y => Hi y ∧ (Event.path k y).site (t0 + d.val) ∈ Sarr d) :=
          probMono fun y hy => ⟨hy.1, harrS y hy.1 d hy.2⟩
      _ ≤ probability Hi * ((Sarr d).card * r (t0 + d.val)) := h1
      _ ≤ probability Hi * (2 * r (t0 + d.val)) := by
          refine mul_le_mul_of_nonneg_left ?_ hP0
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hSarr d) (hr _)
  · intro d e
    exact hal (t0 + (d.val + 1)) (by omega) (by have := d.isLt; omega) (PS e (t0 + (d.val + 1)))
  · intro j hj
    let d : Fin 4 := ⟨j, hj⟩
    let U : Finset Site := Finset.univ.biUnion (fun e : Fin 4 => PS e (t0 + (j + 1)))
    have h1 := hal (t0 + j) (by omega) (by omega) (Sres d ∪ Sarr d)
    have h2 := hal (t0 + (j + 1)) (by omega) (by omega) U
    have hc1 : (((Sres d ∪ Sarr d).card : ℕ) : ℚ) ≤ 4 := by
      have : (Sres d ∪ Sarr d).card ≤ 4 :=
        (Finset.card_union_le _ _).trans (by have := hSres d; have := hSarr d; omega)
      exact_mod_cast this
    have hc2 : (U.card : ℚ) ≤ N j := hN j hj
    have hbad1 := prob_or_le (fun y => Hi y ∧ badE k x t0 PS y j)
      (fun y => Hi y ∧ (Event.path k y).site (t0 + j) ∈ Sres d ∪ Sarr d)
      (fun y => Hi y ∧ (Event.path k y).site (t0 + (j + 1)) ∈ U) (by
        rintro y ⟨hy, hb⟩
        rcases hb with h | h | h
        · exact Or.inl ⟨hy, Finset.mem_union_left _ (hresS y hy d h)⟩
        · exact Or.inl ⟨hy, Finset.mem_union_right _ (harrS y hy d h)⟩
        · right
          refine ⟨hy, ?_⟩
          cases hq : pinAt k PS y (t0 + (j + 1)) with
          | none => rw [hq] at h; exact absurd h (by simp)
          | some l =>
            exact Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ _, pinAt_some k PS hq⟩)
    have hr1 := hr (t0 + j)
    have hr2 := hr (t0 + (j + 1))
    have e1 : probability Hi * (((Sres d ∪ Sarr d).card : ℚ) * r (t0 + j)) ≤ probability Hi * (4 * r (t0 + j)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc1 hr1) hP0
    have e2 : probability Hi * ((U.card : ℚ) * r (t0 + (j + 1))) ≤
        probability Hi * (N j * r (t0 + (j + 1))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc2 hr2) hP0
    unfold etaOf
    calc probability (fun y => Hi y ∧ badE k x t0 PS y j)
        ≤ probability (fun y => Hi y ∧ (Event.path k y).site (t0 + j) ∈ Sres d ∪ Sarr d) +
          probability (fun y => Hi y ∧ (Event.path k y).site (t0 + (j + 1)) ∈ U) := hbad1
      _ ≤ probability Hi * (4 * r (t0 + j)) +
          probability Hi * (N j * r (t0 + (j + 1))) :=
        add_le_add (h1.trans e1) (h2.trans e2)
      _ = probability Hi * (4 * r (t0 + j) +
          N j * r (t0 + (j + 1))) := by ring

/-- **Released helper.**  `Hi` is exposed at the release date `s <= t0`; the rate is the age rate. -/
theorem releasedBounds {Hi : Ticket → Prop} (s : ℕ) (hs : s ≤ t0) (hexpS : Exposed k s Hi)
    (ht : t0 + 4 < 46) (pat : Pat) (Rw : Rows) (hR : Rw.Good) (hl : BLeaf k x t0 PS Hi)
    (hwin : ∀ (y : Ticket) (d : Fin 4), Hi y →
      pat d = decide (Event.digits x (t0 + d.val) ≤ Event.digits y (t0 + d.val)))
    (Sres Sarr : Fin 4 → Finset Site) (hSres : ∀ d, (Sres d).card ≤ 2) (hSarr : ∀ d, (Sarr d).card ≤ 2)
    (hresS : ∀ y, Hi y → ∀ d : Fin 4, resolves k x y (t0 + d.val) → (Event.path k y).site (t0 + d.val) ∈ Sres d)
    (harrS : ∀ y, Hi y → ∀ d : Fin 4, onS k x y (t0 + (d.val + 1)) → (Event.path k y).site (t0 + d.val) ∈ Sarr d)
    (N : ℕ → ℚ) (hN : ∀ j : ℕ, j < 4 →
      ((Finset.univ.biUnion (fun e : Fin 4 => PS e (t0 + (j + 1)))).card : ℚ) ≤ N j)
    (heps : ∀ d : Fin 4, epsB (etaOf t0 N (fun t => rateAfter (t - s))) d < 1)
    (hα : ∀ d : Fin 4, 2 * rateAfter (t0 + d.val - s) /
      (1 - epsB (etaOf t0 N (fun t => rateAfter (t - s))) d) ≤ Rw.alpha d)
    (hβ : ∀ d : Fin 4, 2 * rateAfter (t0 + d.val - s) /
      (1 - epsB (etaOf t0 N (fun t => rateAfter (t - s))) d) ≤ Rw.beta d)
    (hπ : ∀ d e : Fin 4, ((PS e (t0 + (d.val + 1))).card : ℚ) * rateAfter (t0 + (d.val + 1) - s) /
      (1 - epsB (etaOf t0 N (fun t => rateAfter (t - s))) d) ≤ Rw.pin d e) :
    TrueStepBounds (bData k x t0 PS Hi pat).step Rw pat := by
  have hrnn : ∀ t, 0 ≤ rateAfter (t - s) := fun t => by
    unfold rateAfter
    positivity
  exact bBounds_alias k x t0 PS (hexpS.later hs) ht pat Rw hR hl hwin (fun t => rateAfter (t - s)) hrnn
    (fun t h1 h2 S => aliasAfter hexpS (by omega) (by omega) S) Sres Sarr hSres hSarr hresS harrS N hN heps hα hβ hπ

/-- **Pending helper.**  `Hi` is independent of the directions (`hind`, leaf `patIndep`: the win pattern is read off the ranks). -/
theorem pendingBounds {Hi : Ticket → Prop} (hexp : Exposed k t0 Hi) (ht : t0 + 4 < 46) (pat : Pat)
    (Rw : Rows) (hR : Rw.Good) (hl : BLeaf k x t0 PS Hi)
    (hwin : ∀ (y : Ticket) (d : Fin 4), Hi y →
      pat d = decide (Event.digits x (t0 + d.val) ≤ Event.digits y (t0 + d.val)))
    (hind : ∀ (t : ℕ) (S : Finset Site), probability (fun y => Hi y ∧ (Event.path k y).site t ∈ S) ≤
      probability Hi * probability (fun y => (Event.path k y).site t ∈ S))
    (Sres Sarr : Fin 4 → Finset Site) (hSres : ∀ d, (Sres d).card ≤ 2) (hSarr : ∀ d, (Sarr d).card ≤ 2)
    (hresS : ∀ y, Hi y → ∀ d : Fin 4, resolves k x y (t0 + d.val) → (Event.path k y).site (t0 + d.val) ∈ Sres d)
    (harrS : ∀ y, Hi y → ∀ d : Fin 4, onS k x y (t0 + (d.val + 1)) → (Event.path k y).site (t0 + d.val) ∈ Sarr d)
    (N : ℕ → ℚ) (hN : ∀ j : ℕ, j < 4 →
      ((Finset.univ.biUnion (fun e : Fin 4 => PS e (t0 + (j + 1)))).card : ℚ) ≤ N j)
    (heps : ∀ d : Fin 4, epsB (etaOf t0 N (rateWide k)) d < 1)
    (hα : ∀ d : Fin 4, 2 * rateWide k (t0 + d.val) / (1 - epsB (etaOf t0 N (rateWide k)) d) ≤ Rw.alpha d)
    (hβ : ∀ d : Fin 4, 2 * rateWide k (t0 + d.val) / (1 - epsB (etaOf t0 N (rateWide k)) d) ≤ Rw.beta d)
    (hπ : ∀ d e : Fin 4, ((PS e (t0 + (d.val + 1))).card : ℚ) * rateWide k (t0 + (d.val + 1)) /
      (1 - epsB (etaOf t0 N (rateWide k)) d) ≤ Rw.pin d e) :
    TrueStepBounds (bData k x t0 PS Hi pat).step Rw pat := by
  have hrnn : ∀ t, 0 ≤ rateWide k t := fun t => by
    unfold rateWide
    positivity
  refine bBounds_alias k x t0 PS hexp ht pat Rw hR hl hwin (rateWide k) hrnn ?_ Sres Sarr hSres hSarr
    hresS harrS N hN heps hα hβ hπ
  intro t h1 h2 S
  refine (hind t S).trans ?_
  exact mul_le_mul_of_nonneg_left (aliasWide k (by omega) S) (probNN _)

#print axioms bBounds_alias
#print axioms releasedBounds
#print axioms pendingBounds
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
