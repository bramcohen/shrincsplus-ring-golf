import Uniform2754HighSourceOrderedEventOrdLabProof
import Uniform2754HighSourceOrderedEventOrdFormal2
import Uniform2754HighSourceOrderedEventOrdRec2
/-!
The labelled product bound with the canonical-parent kid factors `kidFac2` of `...OrdRec2`
(clyde-highdeep).  No `sorry`.  Additive.  Imports `...OrdLabProof`, `...OrdFormal2`,
`...OrdRec2`.

The proof of `...OrdLabProof` with the uniform kid factor `1 + p * Sh S (t+1) c` replaced by the
per-leg factor `U2 t x c = 1 + p * Sh2 t x c`, where `Sh2` is `Sh` with the coefficients at label
sets holding the own pin `(t+1, c)` set to `0` on the non-canonical legs.  The cover hypothesis
of `GCF2_le_hor` holds because every kid of a gated slice has a canonical present parent: a root
parent, else the least pinned parent (which is in the slice by `gateQ`), else any parent.

* `Sh2`, `U2`, `Kh2` : the per-leg potentials and the kid product as set functions;
* `Kh2_coeff_le` : a coefficient of `Kh2` is at most the splitting sum of `kidFac2`;
* `cover_U2` : the cover hypothesis;
* `GCp_le_coeff2`, `GCp_le_labelled_gen2`, `GCp_le_labelled_hor2` : as in `...OrdLabProof`;
* `labelledBound2_holds` : `LabelledBound2 q r F roots a b N`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
set_option linter.unusedSectionVars false
open Finset
open scoped Classical
noncomputable section

/-- The kid potential on the leg `x → c`: `Sh S (t+1) c` with the coefficients at label sets
holding the own pin `(t+1, c)` removed on the non-canonical legs. -/
def Sh2 (R : Finset Site) (P : Finset Pin) (S : Finset Pin → ℕ → Site → ℚ) (t : ℕ)
    (x c : Site) : SF Pin :=
  ⟨fun A => if (t + 1, c) ∈ A ∧ ¬ canonLeg R P t x c then 0 else (Sh S (t + 1) c).coeff A⟩

theorem Sh2_coeff (R : Finset Site) (P : Finset Pin) (S : Finset Pin → ℕ → Site → ℚ) (t : ℕ)
    (x c : Site) (A : Finset Pin) :
    (Sh2 R P S t x c).coeff A =
      if (t + 1, c) ∈ A ∧ ¬ canonLeg R P t x c then 0 else (Sh S (t + 1) c).coeff A := rfl

/-- The kid factor of the leg `x → c`. -/
def U2 (q : ℚ) (r F : ℕ → ℚ) (roots : ℕ → Finset Site) (P : Finset Pin)
    (S : Finset Pin → ℕ → Site → ℚ) (t : ℕ) (x c : Site) : SF Pin :=
  1 + SF.C (pp q r F t) * Sh2 (roots t) P S t x c

/-- The kid product of a node with the per-leg factors. -/
def Kh2 (q : ℚ) (r F : ℕ → ℚ) (roots : ℕ → Finset Site) (P : Finset Pin)
    (S : Finset Pin → ℕ → Site → ℚ) (t : ℕ) (x : Site) : SF Pin :=
  ∏ c ∈ kids {x}, U2 q r F roots P S t x c

section Lab2
variable {q : ℚ} {r F : ℕ → ℚ} (hr : RatesOK q r F) (roots : ℕ → Finset Site) {a b : ℕ → ℚ}
  (P : Finset Pin) (S : Finset Pin → ℕ → Site → ℚ) (Rc : ℕ → ℕ → Finset Pin → ℚ)

theorem Sh2_coeff_nonneg (hS0 : ∀ A t x, 0 ≤ S A t x) (t : ℕ) (x c : Site) (A : Finset Pin) :
    0 ≤ (Sh2 (roots t) P S t x c).coeff A := by
  rw [Sh2_coeff]
  split_ifs
  · exact le_rfl
  · exact Sh_coeff_nonneg S hS0 (t + 1) c A

theorem Sh2_nonneg (hS0 : ∀ A t x, 0 ≤ S A t x) (t : ℕ) (x c : Site) :
    0 ≤ Sh2 (roots t) P S t x c :=
  SF.le_def.mpr fun A => Sh2_coeff_nonneg roots P S hS0 t x c A

theorem Sh2_coeff_empty (t : ℕ) (x c : Site) :
    (Sh2 (roots t) P S t x c).coeff ∅ = S ∅ (t + 1) c := by
  rw [Sh2_coeff, if_neg (fun h => Finset.notMem_empty _ h.1), Sh_coeff_empty]

theorem Sh2_supp (t : ℕ) (x c : Site) :
    SF.Supp (fun p : Pin => t < p.1) (Sh2 (roots t) P S t x c) := by
  rintro A ⟨p, hp, hnp⟩
  rw [Sh2_coeff]
  split_ifs
  · rfl
  · exact Sh_supp S t c A ⟨p, hp, hnp⟩

theorem Sh_le_Sh2 {t : ℕ} {x c : Site} (hc : canonLeg (roots t) P t x c) :
    Sh S (t + 1) c ≤ Sh2 (roots t) P S t x c :=
  SF.le_def.mpr fun A => by
    rw [Sh2_coeff, if_neg (fun h => h.2 hc)]

include hr

theorem U2_nonneg (hS0 : ∀ A t x, 0 ≤ S A t x) (t : ℕ) (x c : Site) :
    (0 : SF Pin) ≤ U2 q r F roots P S t x c :=
  add_nonneg zero_le_one
    (mul_nonneg (SF.C_nonneg (hr.hpp t)) (Sh2_nonneg roots P S hS0 t x c))

theorem one_le_U2 (hS0 : ∀ A t x, 0 ≤ S A t x) (t : ℕ) (x c : Site) :
    (1 : SF Pin) ≤ U2 q r F roots P S t x c :=
  le_add_of_nonneg_right
    (mul_nonneg (SF.C_nonneg (hr.hpp t)) (Sh2_nonneg roots P S hS0 t x c))

theorem U2_coeff_le (hS0 : ∀ A t x, 0 ≤ S A t x) (t : ℕ) (x c : Site) (A : Finset Pin) :
    (U2 q r F roots P S t x c).coeff A ≤
      if A = ∅ then 1 + pp q r F t * S ∅ (t + 1) c
      else if (t + 1, c) ∈ A ∧ ¬ canonLeg (roots t) P t x c then 0
      else pp q r F t * S A (t + 1) c := by
  unfold U2
  rw [SF.add_coeff, SF.one_coeff, SF.C_mul_coeff]
  by_cases hA : A = ∅
  · subst hA
    rw [if_pos rfl, if_pos rfl, Sh2_coeff_empty]
  · rw [if_neg hA, if_neg hA, zero_add]
    by_cases hz : (t + 1, c) ∈ A ∧ ¬ canonLeg (roots t) P t x c
    · rw [if_pos hz, Sh2_coeff, if_pos hz, mul_zero]
    · rw [if_neg hz, Sh2_coeff, if_neg hz]
      exact mul_le_mul_of_nonneg_left (Sh_coeff_le S hS0 (t + 1) c A) (hr.hpp t)

theorem Kh2_supp (t : ℕ) (x : Site) :
    SF.Supp (fun p : Pin => t < p.1) (Kh2 q r F roots P S t x) := by
  unfold Kh2 U2
  exact SF.Supp.prod _ _ fun c _ =>
    SF.Supp.add (SF.Supp.one _) (SF.Supp.mul (SF.Supp.C _ _) (Sh2_supp roots P S t x c))

theorem Kh2_coeff_not_late (t : ℕ) (x : Site) {A : Finset Pin} (h : ¬ ∀ p ∈ A, t < p.1) :
    (Kh2 q r F roots P S t x).coeff A = 0 := by
  refine Kh2_supp hr roots P S t x A ?_
  by_contra hcon
  exact h fun p hp => by
    by_contra hnp
    exact hcon ⟨p, hp, hnp⟩

theorem Kh2_coeff_le (hS0 : ∀ A t x, 0 ≤ S A t x) (t : ℕ) (x : Site) (A : Finset Pin) :
    (Kh2 q r F roots P S t x).coeff A ≤
      ∑ g ∈ (Fintype.piFinset fun _ : Site => A.powerset).filter (Splits x A),
        kidFac2 q r F (roots t) P S t x g := by
  refine le_trans (SF.prod_coeff_le (fun c => U2 q r F roots P S t x c)
    (fun c => U2_nonneg hr roots P S hS0 t x c) (kids {x}) A) ?_
  refine Finset.sum_le_sum fun g _ => ?_
  unfold kidFac2
  exact Finset.prod_le_prod (fun c _ => SF.coeff_nonneg (U2_nonneg hr roots P S hS0 t x c) _)
    (fun c _ => U2_coeff_le hr roots P S hS0 t x c (g c))

theorem Kh2_coeff_empty (t : ℕ) (x : Site) :
    (Kh2 q r F roots P S t x).coeff ∅ = ∏ c ∈ kids {x}, (1 + pp q r F t * S ∅ (t + 1) c) := by
  unfold Kh2 U2
  rw [SF.prod_coeff_empty]
  refine Finset.prod_congr rfl fun c _ => ?_
  rw [SF.add_coeff, SF.one_coeff, if_pos rfl, SF.C_mul_coeff, Sh2_coeff_empty]

/-- The cover: every kid of a gated slice has a present parent whose leg is canonical. -/
theorem cover_U2 (t : ℕ) (T : Finset Site) (hg : gateQ (roots t) (fun x => (t, x) ∈ P) T)
    (c : Site) (hc : c ∈ kids (T ∪ roots t)) :
    ∃ x ∈ T ∪ roots t, c ∈ kids {x} ∧
      1 + SF.C (pp q r F t) * Sh S (t + 1) c ≤ U2 q r F roots P S t x c := by
  have hle : ∀ x, canonLeg (roots t) P t x c →
      1 + SF.C (pp q r F t) * Sh S (t + 1) c ≤ U2 q r F roots P S t x c :=
    fun x hcan => by
      unfold U2
      exact add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (Sh_le_Sh2 roots P S hcan) (SF.C_nonneg (hr.hpp t)))
  by_cases hroot : ∃ y, c ∈ kids {y} ∧ y ∈ roots t
  · obtain ⟨y, hcy, hyR⟩ := hroot
    exact ⟨y, Finset.mem_union_right _ hyR, hcy, hle y (Or.inl hyR)⟩
  · have hnoroot : ∀ y, c ∈ kids {y} → y ∉ roots t := fun y hcy hyR => hroot ⟨y, hcy, hyR⟩
    by_cases hpin : ∃ y, c ∈ kids {y} ∧ (t, y) ∈ P
    · have hWne : (T.filter (fun y => c ∈ kids {y} ∧ (t, y) ∈ P)).Nonempty := by
        obtain ⟨y, hcy, hyP⟩ := hpin
        exact ⟨y, Finset.mem_filter.mpr ⟨hg.2 y hyP, hcy, hyP⟩⟩
      have hmin := Finset.min'_mem _ hWne
      rw [Finset.mem_filter] at hmin
      refine ⟨_, Finset.mem_union_left _ hmin.1, hmin.2.1, hle _ (Or.inr ⟨hnoroot, ?_⟩)⟩
      intro y hcy hyP
      exact ⟨hmin.2.2, Finset.min'_le _ y (Finset.mem_filter.mpr ⟨hg.2 y hyP, hcy, hyP⟩)⟩
    · rw [kids_eq_biUnion (T ∪ roots t)] at hc
      obtain ⟨x, hxZ, hcx⟩ := Finset.mem_biUnion.mp hc
      exact ⟨x, hxZ, hcx, hle x (Or.inr ⟨hnoroot, fun y hcy hyP => absurd ⟨y, hcy, hyP⟩ hpin⟩)⟩

/-! ### The node conditions, coefficientwise -/

theorem lab_hPin2 (N : ℕ) (hb : ∀ t, 0 ≤ b t) (hS0 : ∀ A t x, 0 ≤ S A t x)
    (hForced : ∀ t x (A : Finset Pin), t < N → x ∉ roots t → (t, x) ∈ P → (t, x) ∉ A →
      (∀ p ∈ A, t < p.1) →
      (1 + b t) ^ (if (t, sh x) ∈ P then 1 else 0) * bumpS (b t) (roots t) x *
        ∑ g ∈ (Fintype.piFinset fun _ : Site => A.powerset).filter (Splits x A), kidFac2 q r F (roots t) P S t x g
        ≤ S (insert (t, x) A) t x)
    (t : ℕ) (ht : t < N) (x : Site) (hxR : x ∉ roots t) (hxP : (t, x) ∈ P) :
    bumpA (SF.C (b t)) (roots t) x * (omL P b t x * Kh2 q r F roots P S t x) ≤ Sh S t x := by
  have hbump : bumpA (SF.C (b t) : SF Pin) (roots t) x = SF.C (bumpS (b t) (roots t) x) := by
    unfold bumpA bumpS
    split_ifs
    · rw [map_add, map_one]
    · rw [map_one]
  have hbu0 : 0 ≤ bumpS (b t) (roots t) x := le_trans zero_le_one (one_le_bumpS (hb t) _ _)
  have hc0 : (0 : ℚ) ≤ (1 + b t) ^ (if (t, sh x) ∈ P then 1 else 0) :=
    pow_nonneg (add_nonneg zero_le_one (hb t)) _
  refine SF.le_def.mpr fun A' => ?_
  rw [hbump]
  unfold omL
  rw [mul_assoc, SF.C_mul_coeff, SF.C_mul_coeff, SF.X_mul_coeff]
  by_cases hx : (t, x) ∈ A'
  · rw [if_pos hx]
    by_cases hl : ∀ p ∈ A'.erase (t, x), t < p.1
    · have hK := Kh2_coeff_le hr roots P S hS0 t x (A'.erase (t, x))
      have hF := hForced t x (A'.erase (t, x)) ht hxR hxP (Finset.notMem_erase _ _) hl
      rw [Finset.insert_erase hx] at hF
      have hval : (Sh S t x).coeff A' = S A' t x := by
        rw [Sh_coeff, if_pos]
        intro p hp
        by_cases hpe : p = (t, x)
        · exact Or.inr hpe
        · exact Or.inl (hl p (Finset.mem_erase.mpr ⟨hpe, hp⟩))
      rw [hval]
      refine le_trans ?_ hF
      calc bumpS (b t) (roots t) x * ((1 + b t) ^ (if (t, sh x) ∈ P then 1 else 0) *
              (Kh2 q r F roots P S t x).coeff (A'.erase (t, x)))
          ≤ bumpS (b t) (roots t) x * ((1 + b t) ^ (if (t, sh x) ∈ P then 1 else 0) *
              ∑ g ∈ (Fintype.piFinset fun _ : Site => (A'.erase (t, x)).powerset).filter
                (Splits x (A'.erase (t, x))), kidFac2 q r F (roots t) P S t x g) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hK hc0) hbu0
        _ = (1 + b t) ^ (if (t, sh x) ∈ P then 1 else 0) * bumpS (b t) (roots t) x *
              ∑ g ∈ (Fintype.piFinset fun _ : Site => (A'.erase (t, x)).powerset).filter
                (Splits x (A'.erase (t, x))), kidFac2 q r F (roots t) P S t x g := by ring
    · rw [Kh2_coeff_not_late hr roots P S t x hl, mul_zero, mul_zero]
      exact Sh_coeff_nonneg S hS0 t x A'
  · rw [if_neg hx, mul_zero, mul_zero]
    exact Sh_coeff_nonneg S hS0 t x A'

theorem lab_hEv2 (N : ℕ) (hb : ∀ t, 0 ≤ b t) (hS0 : ∀ A t x, 0 ≤ S A t x)
    (hEv : ∀ t x (A : Finset Pin), t < N → x ∉ roots t → (t, x) ∉ P → rootPartner (roots t) x →
      (∀ p ∈ A, t < p.1) →
      (1 + b t) * ∑ g ∈ (Fintype.piFinset fun _ : Site => A.powerset).filter (Splits x A),
        kidFac2 q r F (roots t) P S t x g ≤ S A t x)
    (t : ℕ) (ht : t < N) (x : Site) (hxR : x ∉ roots t) (hxP : (t, x) ∉ P)
    (hrp : sh x ∈ roots t ∨ ∃ y ∈ roots t, sh y = x) :
    (1 + SF.C (b t)) * Kh2 q r F roots P S t x ≤ Sh S t x := by
  have e : (1 : SF Pin) + SF.C (b t) = SF.C (1 + b t) := by rw [map_add, map_one]
  refine SF.le_def.mpr fun A => ?_
  rw [e, SF.C_mul_coeff]
  by_cases hl : ∀ p ∈ A, t < p.1
  · rw [Sh_coeff_late S t x hl]
    exact le_trans (mul_le_mul_of_nonneg_left (Kh2_coeff_le hr roots P S hS0 t x A)
      (add_nonneg zero_le_one (hb t))) (hEv t x A ht hxR hxP hrp hl)
  · rw [Kh2_coeff_not_late hr roots P S t x hl, mul_zero]
    exact Sh_coeff_nonneg S hS0 t x A

theorem lab_hGen2 (N : ℕ) (hS0 : ∀ A t x, 0 ≤ S A t x)
    (hGenC : ∀ t x (A : Finset Pin), t < N → x ∉ roots t → (t, x) ∉ P → ¬ rootPartner (roots t) x →
      A ≠ ∅ → (∀ p ∈ A, t < p.1) →
      ∑ g ∈ (Fintype.piFinset fun _ : Site => A.powerset).filter (Splits x A), kidFac2 q r F (roots t) P S t x g
        ≤ S A t x)
    (hGen0 : ∀ t x, t < N → x ∉ roots t → (t, x) ∉ P → ¬ rootPartner (roots t) x →
      (∏ c ∈ kids {x}, (1 + pp q r F t * S ∅ (t + 1) c)) - 1 ≤ S ∅ t x)
    (t : ℕ) (ht : t < N) (x : Site) (hxR : x ∉ roots t) (hxP : (t, x) ∉ P)
    (hrp : ¬ (sh x ∈ roots t ∨ ∃ y ∈ roots t, sh y = x)) :
    Kh2 q r F roots P S t x - 1 ≤ Sh S t x := by
  refine SF.le_def.mpr fun A => ?_
  rw [SF.sub_coeff, SF.one_coeff]
  by_cases hA : A = ∅
  · subst hA
    rw [if_pos rfl, Sh_coeff_empty, Kh2_coeff_empty hr roots P S t x]
    exact hGen0 t x ht hxR hxP hrp
  · rw [if_neg hA, sub_zero]
    by_cases hl : ∀ p ∈ A, t < p.1
    · rw [Sh_coeff_late S t x hl]
      exact le_trans (Kh2_coeff_le hr roots P S hS0 t x A) (hGenC t x A ht hxR hxP hrp hA hl)
    · rw [Kh2_coeff_not_late hr roots P S t x hl]
      exact Sh_coeff_nonneg S hS0 t x A

theorem rootK_coeff_le2 (hroot1 : ∀ t, (roots t).card ≤ 1) (hS0 : ∀ A t x, 0 ≤ S A t x)
    (t : ℕ) (B0 : Finset Pin) :
    (∏ x ∈ roots t, Kh2 q r F roots P S t x).coeff B0 ≤
      ∑ g ∈ (Fintype.piFinset fun _ : Site => B0.powerset).filter (SplitsR (roots t) B0),
        ∏ x ∈ roots t, kidFac2 q r F (roots t) P S t x g := by
  rcases Finset.eq_empty_or_nonempty (roots t) with h0 | hne
  · rw [h0]
    have hk : kids (∅ : Finset Site) = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun c hc => ?_
      obtain ⟨x, hx, _⟩ := (mem_kids _ _).mp hc
      exact Finset.notMem_empty x hx
    have hpred : ∀ g : Site → Finset Pin,
        SplitsR (∅ : Finset Site) B0 g ↔ SplitOn (∅ : Finset Site) B0 g := by
      intro g
      unfold SplitsR SplitOn
      rw [hk]
    have h := SF.prod_coeff_le (fun _ : Site => (1 : SF Pin)) (fun _ => zero_le_one)
      (∅ : Finset Site) B0
    rw [Finset.filter_congr (fun g _ => hpred g)]
    simp only [Finset.prod_empty] at h ⊢
    exact h
  · obtain ⟨ρ, hρ⟩ : ∃ ρ, roots t = {ρ} :=
      Finset.card_eq_one.mp (le_antisymm (hroot1 t) (Finset.card_pos.mpr hne))
    have key : ∀ (R : Finset Site), R = {ρ} →
        (∏ x ∈ R, Kh2 q r F roots P S t x).coeff B0 ≤
          ∑ g ∈ (Fintype.piFinset fun _ : Site => B0.powerset).filter (SplitsR R B0),
            ∏ x ∈ R, kidFac2 q r F (roots t) P S t x g := by
      intro R hR
      subst hR
      simp only [Finset.prod_singleton]
      exact Kh2_coeff_le hr roots P S hS0 t ρ B0
    exact key (roots t) hρ

theorem lab_hRS2 (hroot1 : ∀ t, (roots t).card ≤ 1) (hS0 : ∀ A t x, 0 ≤ S A t x)
    (hRc0 : ∀ n t B, 0 ≤ Rc n t B)
    (hRcS : ∀ n t (B : Finset Pin), (∀ p ∈ B, t < p.1) →
      ∑ B0 ∈ B.powerset, ∑ g ∈ (Fintype.piFinset fun _ : Site => B0.powerset).filter
          (SplitsR (roots t) B0),
        (∏ x ∈ roots t, kidFac2 q r F (roots t) P S t x g) * Rc n (t + 1) (B \ B0) ≤ Rc (n + 1) t B)
    (n t : ℕ) :
    (∏ x ∈ roots t, Kh2 q r F roots P S t x) * Rh Rc n (t + 1) ≤ Rh Rc (n + 1) t := by
  refine SF.le_def.mpr fun B => ?_
  by_cases hl : ∀ p ∈ B, t < p.1
  · rw [Rh_coeff, if_pos hl, SF.mul_coeff]
    refine le_trans (Finset.sum_le_sum fun B0 _ => ?_) (hRcS n t B hl)
    rw [← Finset.sum_mul]
    exact mul_le_mul (rootK_coeff_le2 hr roots P S hroot1 hS0 t B0)
      (Rh_coeff_le Rc hRc0 n (t + 1) (B \ B0)) (Rh_coeff_nonneg Rc hRc0 n (t + 1) (B \ B0))
      (Finset.sum_nonneg fun g _ => Finset.prod_nonneg fun x _ =>
        kidFac2_nonneg hr (roots t) P hS0 t x g)
  · have hsupp : SF.Supp (fun p : Pin => t < p.1)
        ((∏ x ∈ roots t, Kh2 q r F roots P S t x) * Rh Rc n (t + 1)) :=
      SF.Supp.mul (SF.Supp.prod _ _ fun x _ => Kh2_supp hr roots P S t x) (Rh_supp Rc n t)
    have hz : ((∏ x ∈ roots t, Kh2 q r F roots P S t x) * Rh Rc n (t + 1)).coeff B = 0 := by
      refine hsupp B ?_
      by_contra hcon
      exact hl fun p hp => by
        by_contra hnp
        exact hcon ⟨p, hp, hnp⟩
    rw [hz]
    exact Rh_coeff_nonneg Rc hRc0 (n + 1) t B

/-! ### The pinned sum is a coefficient -/


/-! ### The pinned sum is a coefficient -/

theorem GCp_le_coeff2 (ha : ∀ t, 0 ≤ a t) (hb : ∀ t, 0 ≤ b t) :
    ∀ (n t : ℕ) (T : Finset Site) (Q : Fin (n + 1) → Finset Site),
      pinsOf t Q = P.filter (fun p => t ≤ p.1) →
      GCp q r F roots a b n t T Q ≤
        (GCF2 roots (fun t x => (t, x) ∈ P) (fun t => (SF.C (a t) : SF Pin))
          (fun t => SF.C (b t)) (fun t => SF.C (pp q r F t)) (omL P b) n t T).coeff
          (pinsOf t Q) := by
  have ha1 : ∀ t, 0 ≤ 1 + a t := fun t => add_nonneg zero_le_one (ha t)
  have hb1 : ∀ t, 0 ≤ 1 + b t := fun t => add_nonneg zero_le_one (hb t)
  have hω0 : ∀ t x, (0 : SF Pin) ≤ omL P b t x := fun t x =>
    mul_nonneg (SF.C_nonneg (pow_nonneg (hb1 t) _)) (SF.X_nonneg _)
  have hnn : ∀ (n t : ℕ) (T : Finset Site) (A : Finset Pin),
      0 ≤ (GCF2 roots (fun t x => (t, x) ∈ P) (fun t => (SF.C (a t) : SF Pin))
        (fun t => SF.C (b t)) (fun t => SF.C (pp q r F t)) (omL P b) n t T).coeff A :=
    fun n t T A => SF.coeff_nonneg (GCF2_nonneg roots (fun t x => (t, x) ∈ P) (omL P b)
      (fun t => SF.C_nonneg (ha t)) (fun t => SF.C_nonneg (hb t))
      (fun t => SF.C_nonneg (hr.hpp t)) hω0 n t T) A
  intro n
  induction n with
  | zero =>
    intro t T Q hQ
    by_cases hO : ordNodes (roots t) T = Q 0
    · by_cases hT : T ⊆ roots t
      · have hOe : ordNodes (roots t) T = ∅ := by
          refine Finset.eq_empty_of_forall_notMem fun x hx => ?_
          obtain ⟨hxT, hxR, _⟩ := mem_ordNodes.1 hx
          exact hxR (hT hxT)
        have hP0 : pinsOf t Q = ∅ := pinsOf_one_empty (hO.symm.trans hOe)
        have e1 : (1 + SF.C (a t) : SF Pin) ^ (T ∩ roots t).card =
            SF.C ((1 + a t) ^ (T ∩ roots t).card) := by rw [map_pow, map_add, map_one]
        show (if ordNodes (roots t) T = Q 0 then
            (if T ⊆ roots t then (1 + a t) ^ (T ∩ roots t).card else 0) else 0) ≤
          (if T ⊆ roots t then (1 + SF.C (a t) : SF Pin) ^ (T ∩ roots t).card else 0).coeff
            (pinsOf t Q)
        rw [if_pos hO, if_pos hT, if_pos hT, hP0, e1, SF.C_coeff, if_pos rfl]
      · have hz : GCp q r F roots a b 0 t T Q = 0 := by
          show (if ordNodes (roots t) T = Q 0 then
            (if T ⊆ roots t then (1 + a t) ^ (T ∩ roots t).card else 0) else 0) = 0
          rw [if_pos hO, if_neg hT]
        rw [hz]
        exact hnn 0 t T _
    · have hz : GCp q r F roots a b 0 t T Q = 0 := by
        show (if ordNodes (roots t) T = Q 0 then
          (if T ⊆ roots t then (1 + a t) ^ (T ∩ roots t).card else 0) else 0) = 0
        rw [if_neg hO]
      rw [hz]
      exact hnn 0 t T _
  | succ n ih =>
    intro t T Q hQ
    by_cases hO : ordNodes (roots t) T = Q 0
    swap
    · have hz : GCp q r F roots a b (n + 1) t T Q = 0 := by
        show (if ordNodes (roots t) T = Q 0 then
          (1 + a t) ^ (T ∩ roots t).card *
            ((1 + b t) ^ pairsOf (T ∪ roots t) *
              ∑ T' ∈ (kids (T ∪ roots t)).powerset,
                if coreOK (roots t) T T' then
                  (F (t + 1) / (q * r t + F (t + 1))) ^ T'.card *
                    GCp q r F roots a b n (t + 1) T' (Fin.tail Q)
                else 0)
          else 0) = 0
        rw [if_neg hO]
      rw [hz]
      exact hnn (n + 1) t T _
    have hmemQ : ∀ x, x ∈ ordNodes (roots t) T → (t, x) ∈ pinsOf t Q := fun x hx =>
      pinsOf_zero_mem.mpr (hO ▸ hx)
    have hpinO : ∀ x, (t, x) ∈ P → x ∈ ordNodes (roots t) T := by
      intro x hx
      have h1 : (t, x) ∈ pinsOf t Q := by
        rw [hQ]
        exact Finset.mem_filter.mpr ⟨hx, le_rfl⟩
      rw [hO]
      exact pinsOf_zero_mem.mp h1
    have hgate : gateQ (roots t) (fun x => (t, x) ∈ P) T := by
      refine ⟨fun x _ _ => ⟨fun hx => ?_, fun hx => hpinO x hx⟩, fun x hx => (mem_ordNodes.1 (hpinO x hx)).1⟩
      have h1 := hmemQ x hx
      rw [hQ] at h1
      exact (Finset.mem_filter.mp h1).1
    have hsub : (ordNodes (roots t) T).image (fun x => ((t, x) : Pin)) ⊆ pinsOf t Q := by
      intro p hp
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
      exact hmemQ x hx
    have hD : pinsOf t Q \ (ordNodes (roots t) T).image (fun x => ((t, x) : Pin)) =
        pinsOf (t + 1) (Fin.tail Q) := by
      rw [hO, pinsOf_succ]
      refine Finset.union_sdiff_cancel_left (Finset.disjoint_left.mpr fun p h1 h2 => ?_)
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp h1
      exact Nat.not_succ_le_self t (pinsOf_date h2)
    have hQ' : pinsOf (t + 1) (Fin.tail Q) = P.filter (fun p => t + 1 ≤ p.1) := by
      ext p
      constructor
      · intro hp
        have h1 : p ∈ pinsOf t Q := by
          rw [pinsOf_succ]
          exact Finset.mem_union_right _ hp
        rw [hQ] at h1
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h1).1, pinsOf_date hp⟩
      · intro hp
        obtain ⟨hpP, hpd⟩ := Finset.mem_filter.mp hp
        have h1 : p ∈ pinsOf t Q := by
          rw [hQ]
          exact Finset.mem_filter.mpr ⟨hpP, Nat.le_of_succ_le hpd⟩
        rw [pinsOf_succ] at h1
        rcases Finset.mem_union.mp h1 with h | h
        · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp h
          exact absurd hpd (Nat.not_succ_le_self t)
        · exact h
    have e1 : (1 + SF.C (a t) : SF Pin) ^ (T ∩ roots t).card =
        SF.C ((1 + a t) ^ (T ∩ roots t).card) := by rw [map_pow, map_add, map_one]
    have e2 : (1 + SF.C (b t) : SF Pin) ^ rootPairs (roots t) T =
        SF.C ((1 + b t) ^ rootPairs (roots t) T) := by rw [map_pow, map_add, map_one]
    -- the pair factor of the ordinary nodes
    have hcx : (1 + b t) ^ ordPairs (roots t) T ≤
        ∏ x ∈ ordNodes (roots t) T, (1 + b t) ^ (if (t, sh x) ∈ P then 1 else 0) := by
      have e : ∀ x : Site, (1 + b t) ^ (if (t, sh x) ∈ P then 1 else 0) =
          if (t, sh x) ∈ P then 1 + b t else 1 := by
        intro x
        split_ifs
        · exact pow_one _
        · exact pow_zero _
      rw [Finset.prod_congr rfl (fun x _ => e x), Finset.prod_ite, Finset.prod_const,
        Finset.prod_const_one, mul_one]
      refine pow_le_pow_right₀ (le_add_of_nonneg_right (hb t)) ?_
      unfold ordPairs
      refine Finset.card_le_card fun x hx => ?_
      rw [Finset.mem_filter, Finset.mem_union, Finset.mem_union] at hx
      obtain ⟨hx1, hx2, hx3, hx4⟩ := hx
      have hxT : x ∈ T := hx1.resolve_right hx3
      have hsT : sh x ∈ T := hx2.resolve_right hx4
      have hsO : sh x ∈ ordNodes (roots t) T :=
        mem_ordNodes.2 ⟨hsT, hx4, Or.inr ⟨x, hxT, hx3, rfl⟩⟩
      have h1 := hmemQ (sh x) hsO
      rw [hQ] at h1
      exact Finset.mem_filter.mpr ⟨mem_ordNodes.2 ⟨hxT, hx3, Or.inl ⟨hsT, hx4⟩⟩,
        (Finset.mem_filter.mp h1).1⟩
    have hsum : ∑ T' ∈ (kids (T ∪ roots t)).powerset,
          (if coreOK (roots t) T T' then
            pp q r F t ^ T'.card * GCp q r F roots a b n (t + 1) T' (Fin.tail Q)
          else 0) ≤
        ∑ T' ∈ (kids (T ∪ roots t)).powerset,
          (if coreOK (roots t) T T' then
            (SF.C (pp q r F t) : SF Pin) ^ T'.card *
              GCF2 roots (fun t x => (t, x) ∈ P) (fun t => (SF.C (a t) : SF Pin))
                (fun t => SF.C (b t)) (fun t => SF.C (pp q r F t)) (omL P b) n (t + 1) T'
          else 0).coeff (pinsOf (t + 1) (Fin.tail Q)) := by
      refine Finset.sum_le_sum fun T' _ => ?_
      by_cases hc : coreOK (roots t) T T'
      · rw [if_pos hc, if_pos hc, ← map_pow, SF.C_mul_coeff]
        exact mul_le_mul_of_nonneg_left (ih (t + 1) T' (Fin.tail Q) hQ')
          (pow_nonneg (hr.hpp t) _)
      · rw [if_neg hc, if_neg hc, SF.zero_coeff]
    have hsum0 : 0 ≤ ∑ T' ∈ (kids (T ∪ roots t)).powerset,
          (if coreOK (roots t) T T' then
            (SF.C (pp q r F t) : SF Pin) ^ T'.card *
              GCF2 roots (fun t x => (t, x) ∈ P) (fun t => (SF.C (a t) : SF Pin))
                (fun t => SF.C (b t)) (fun t => SF.C (pp q r F t)) (omL P b) n (t + 1) T'
          else 0).coeff (pinsOf (t + 1) (Fin.tail Q)) := by
      refine Finset.sum_nonneg fun T' _ => ?_
      by_cases hc : coreOK (roots t) T T'
      · rw [if_pos hc, ← map_pow, SF.C_mul_coeff]
        exact mul_nonneg (pow_nonneg (hr.hpp t) _) (hnn n (t + 1) T' _)
      · rw [if_neg hc, SF.zero_coeff]
    show (if ordNodes (roots t) T = Q 0 then
        (1 + a t) ^ (T ∩ roots t).card *
          ((1 + b t) ^ pairsOf (T ∪ roots t) *
            ∑ T' ∈ (kids (T ∪ roots t)).powerset,
              if coreOK (roots t) T T' then
                pp q r F t ^ T'.card * GCp q r F roots a b n (t + 1) T' (Fin.tail Q)
              else 0)
        else 0) ≤
      (if gateQ (roots t) (fun x => (t, x) ∈ P) T then
        (1 + SF.C (a t) : SF Pin) ^ (T ∩ roots t).card *
          ((1 + SF.C (b t)) ^ rootPairs (roots t) T *
            ((∏ x ∈ ordNodes (roots t) T, omL P b t x) *
              ∑ T' ∈ (kids (T ∪ roots t)).powerset,
                if coreOK (roots t) T T' then
                  (SF.C (pp q r F t) : SF Pin) ^ T'.card *
                    GCF2 roots (fun t x => (t, x) ∈ P) (fun t => (SF.C (a t) : SF Pin))
                      (fun t => SF.C (b t)) (fun t => SF.C (pp q r F t)) (omL P b) n (t + 1) T'
                else 0))
        else 0).coeff (pinsOf t Q)
    rw [if_pos hO, if_pos hgate, e1, e2, SF.C_mul_coeff, SF.C_mul_coeff,
      omProd_coeff P t _ _ _ hsub, hD, SF.sum_coeff, pairsOf_split, pow_add, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (ha1 t) _)
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (hb1 t) _)
    exact le_trans (mul_le_mul_of_nonneg_left hsum (pow_nonneg (hb1 t) _))
      (mul_le_mul_of_nonneg_right hcx hsum0)

/-! ### A coefficient of the product of the potentials is at most the labelling sum -/


/-! ### The labelled product form -/

theorem GCp_le_labelled_gen2 (N : ℕ) (ha : ∀ t, 0 ≤ a t) (hb : ∀ t, 0 ≤ b t)
    (hroot1 : ∀ t, (roots t).card ≤ 1)
    (hS0 : ∀ A t x, 0 ≤ S A t x) (hRc0 : ∀ n t B, 0 ≤ Rc n t B)
    (hHit : ∀ t x, x ∈ roots t → 1 + a t ≤ S ∅ t x)
    (hForced : ∀ t x (A : Finset Pin), t < N → x ∉ roots t → (t, x) ∈ P → (t, x) ∉ A →
      (∀ p ∈ A, t < p.1) →
      (1 + b t) ^ (if (t, sh x) ∈ P then 1 else 0) * bumpS (b t) (roots t) x *
        ∑ g ∈ (Fintype.piFinset fun _ : Site => A.powerset).filter (Splits x A), kidFac2 q r F (roots t) P S t x g
        ≤ S (insert (t, x) A) t x)
    (hEv : ∀ t x (A : Finset Pin), t < N → x ∉ roots t → (t, x) ∉ P → rootPartner (roots t) x →
      (∀ p ∈ A, t < p.1) →
      (1 + b t) * ∑ g ∈ (Fintype.piFinset fun _ : Site => A.powerset).filter (Splits x A),
        kidFac2 q r F (roots t) P S t x g ≤ S A t x)
    (hGenC : ∀ t x (A : Finset Pin), t < N → x ∉ roots t → (t, x) ∉ P → ¬ rootPartner (roots t) x →
      A ≠ ∅ → (∀ p ∈ A, t < p.1) →
      ∑ g ∈ (Fintype.piFinset fun _ : Site => A.powerset).filter (Splits x A), kidFac2 q r F (roots t) P S t x g
        ≤ S A t x)
    (hGen0 : ∀ t x, t < N → x ∉ roots t → (t, x) ∉ P → ¬ rootPartner (roots t) x →
      (∏ c ∈ kids {x}, (1 + pp q r F t * S ∅ (t + 1) c)) - 1 ≤ S ∅ t x)
    (hRcZ : ∀ t, 1 ≤ Rc 0 t ∅)
    (hRcS : ∀ n t (B : Finset Pin), (∀ p ∈ B, t < p.1) →
      ∑ B0 ∈ B.powerset, ∑ g ∈ (Fintype.piFinset fun _ : Site => B0.powerset).filter
          (SplitsR (roots t) B0),
        (∏ x ∈ roots t, kidFac2 q r F (roots t) P S t x g) * Rc n (t + 1) (B \ B0) ≤ Rc (n + 1) t B)
    (n t : ℕ) (T : Finset Site) (Q : Fin (n + 1) → Finset Site) (htn : t + n ≤ N)
    (hQ : pinsOf t Q = P.filter (fun p => t ≤ p.1)) :
    GCp q r F roots a b n t T Q ≤
      ∑ ℓ ∈ Fintype.piFinset (fun _ : Site => (P.filter (fun p => t ≤ p.1)).powerset),
        ∑ B ∈ (P.filter (fun p => t ≤ p.1)).powerset,
          if Labelling t (P.filter (fun p => t ≤ p.1)) T ℓ B then
            (∏ x ∈ T, S (ℓ x) t x) * Rc n t B else 0 := by
  have hb1 : ∀ t, 0 ≤ 1 + b t := fun t => add_nonneg zero_le_one (hb t)
  have h1 := GCp_le_coeff2 hr roots P ha hb n t T Q hQ
  have h2 := SF.le_def.mp (GCF2_le_hor roots (fun t x => (t, x) ∈ P)
    (a := fun t => (SF.C (a t) : SF Pin)) (b := fun t => SF.C (b t))
    (p := fun t => SF.C (pp q r F t)) (omL P b) (Sh S) (Rh Rc) (U2 q r F roots P S) N
    (fun t => SF.C_nonneg (ha t)) (fun t => SF.C_nonneg (hb t))
    (fun t => SF.C_nonneg (hr.hpp t))
    (fun t x => mul_nonneg (SF.C_nonneg (pow_nonneg (hb1 t) _)) (SF.X_nonneg _))
    hroot1 (fun t x => Sh_nonneg S hS0 t x) (fun n t => Rh_nonneg Rc hRc0 n t)
    (fun t => lab_hRZ hr Rc hRc0 hRcZ t)
    (fun t x c => one_le_U2 hr roots P S hS0 t x c)
    (fun t T hg c hc => cover_U2 hr roots P S t T hg c hc)
    (fun n t => lab_hRS2 hr roots P S Rc hroot1 hS0 hRc0 hRcS n t)
    (fun t x hx => lab_hHit hr roots S hS0 hHit t x hx)
    (fun t x ht hxR hxP => lab_hPin2 hr roots P S N hb hS0 hForced t ht x hxR hxP)
    (fun t x ht hxR hxP hrp => lab_hEv2 hr roots P S N hb hS0 hEv t ht x hxR hxP hrp)
    (fun t x ht hxR hxP hrp => lab_hGen2 hr roots P S N hS0 hGenC hGen0 t ht x hxR hxP hrp)
    n t T htn) (pinsOf t Q)
  have h3 := coeff_le_labelling S Rc hS0 hRc0 n t T (pinsOf t Q)
  rw [hQ] at h3
  rw [hQ] at h2
  rw [hQ] at h1
  exact le_trans h1 (le_trans h2 h3)
end Lab2

/-- The labelled product form with horizon `N` and the canonical-parent kid factors. -/
theorem GCp_le_labelled_hor2 {q : ℚ} {r F : ℕ → ℚ} (hr : RatesOK q r F) (roots : ℕ → Finset Site)
    {a b : ℕ → ℚ} (ha : ∀ t, 0 ≤ a t) (hb : ∀ t, 0 ≤ b t) (hroot1 : ∀ t, (roots t).card ≤ 1)
    (N : ℕ) (P : Finset Pin) (S : Finset Pin → ℕ → Site → ℚ) (Rc : ℕ → ℕ → Finset Pin → ℚ)
    (hS0 : ∀ A t x, 0 ≤ S A t x) (hRc0 : ∀ n t B, 0 ≤ Rc n t B)
    (hHit : ∀ t x, x ∈ roots t → 1 + a t ≤ S ∅ t x)
    (hForced : ∀ t x (A : Finset Pin), t < N → x ∉ roots t → (t, x) ∈ P → (t, x) ∉ A →
      (∀ p ∈ A, t < p.1) →
      (1 + b t) ^ (if (t, sh x) ∈ P then 1 else 0) * bumpS (b t) (roots t) x *
        ∑ g ∈ (Fintype.piFinset fun _ : Site => A.powerset).filter (Splits x A), kidFac2 q r F (roots t) P S t x g
        ≤ S (insert (t, x) A) t x)
    (hEv : ∀ t x (A : Finset Pin), t < N → x ∉ roots t → (t, x) ∉ P → rootPartner (roots t) x →
      (∀ p ∈ A, t < p.1) →
      (1 + b t) * ∑ g ∈ (Fintype.piFinset fun _ : Site => A.powerset).filter (Splits x A),
        kidFac2 q r F (roots t) P S t x g ≤ S A t x)
    (hGenC : ∀ t x (A : Finset Pin), t < N → x ∉ roots t → (t, x) ∉ P → ¬ rootPartner (roots t) x →
      A ≠ ∅ → (∀ p ∈ A, t < p.1) →
      ∑ g ∈ (Fintype.piFinset fun _ : Site => A.powerset).filter (Splits x A), kidFac2 q r F (roots t) P S t x g
        ≤ S A t x)
    (hGen0 : ∀ t x, t < N → x ∉ roots t → (t, x) ∉ P → ¬ rootPartner (roots t) x →
      (∏ c ∈ kids {x}, (1 + pp q r F t * S ∅ (t + 1) c)) - 1 ≤ S ∅ t x)
    (hRcZ : ∀ t, 1 ≤ Rc 0 t ∅)
    (hRcS : ∀ n t (B : Finset Pin), (∀ p ∈ B, t < p.1) →
      ∑ B0 ∈ B.powerset, ∑ g ∈ (Fintype.piFinset fun _ : Site => B0.powerset).filter
          (SplitsR (roots t) B0),
        (∏ x ∈ roots t, kidFac2 q r F (roots t) P S t x g) * Rc n (t + 1) (B \ B0) ≤ Rc (n + 1) t B) :
    ∀ (n t : ℕ) (T : Finset Site) (Q : Fin (n + 1) → Finset Site), t + n ≤ N →
      pinsOf t Q = P →
      GCp q r F roots a b n t T Q ≤
        ∑ ℓ ∈ Fintype.piFinset (fun _ : Site => P.powerset), ∑ B ∈ P.powerset,
          if Labelling t P T ℓ B then (∏ x ∈ T, S (ℓ x) t x) * Rc n t B else 0 := by
  intro n t T Q htn hQ
  have hP : P.filter (fun p => t ≤ p.1) = P := by
    refine Finset.filter_true_of_mem fun p hp => ?_
    rw [← hQ] at hp
    exact pinsOf_date hp
  have h := GCp_le_labelled_gen2 hr roots P S Rc N ha hb hroot1 hS0 hRc0 hHit hForced hEv hGenC
    hGen0 hRcZ hRcS n t T Q htn (hQ.trans hP.symm)
  rw [hP] at h
  exact h


/-- `LabelledBound2` of `...OrdRec2` holds. -/
theorem labelledBound2_holds {q : ℚ} {r F : ℕ → ℚ} (hr : RatesOK q r F) (roots : ℕ → Finset Site)
    {a b : ℕ → ℚ} (ha : ∀ t, 0 ≤ a t) (hb : ∀ t, 0 ≤ b t) (hroot1 : ∀ t, (roots t).card ≤ 1)
    (N : ℕ) : LabelledBound2 q r F roots a b N := by
  intro P S Rc hS0 hRc0 hHit hForced hEv hGenC hGen0 hRcZ hRcS n t T Q htn hQ
  exact GCp_le_labelled_hor2 hr roots ha hb hroot1 N P S Rc hS0 hRc0 hHit hForced hEv hGenC
    hGen0 hRcZ hRcS n t T Q htn hQ

#print axioms GCp_le_coeff2
#print axioms GCp_le_labelled_hor2
#print axioms labelledBound2_holds
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
