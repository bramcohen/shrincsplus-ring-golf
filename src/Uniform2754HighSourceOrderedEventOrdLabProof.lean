import Uniform2754HighSourceOrderedEventOrdLab
import Uniform2754HighSourceOrderedEventOrdConv
import Uniform2754HighSourceOrderedEventOrdFormal
/-!
Proof of the labelled product form (clyde-highdeep).  No `sorry`.  Additive.
Imports `...OrdLab` (the definitions and the statement), `...OrdConv` (set functions with the
disjoint-union convolution) and `...OrdFormal` (the supersolution over an ordered ring).

The sums over splittings and over labellings are coefficients of products of set functions, so
the statement is `GCF_le` in the ring `SF Pin`, read coefficientwise:
* `Sh S t x`, `Rh Rc n t` : the potentials as set functions, cut down to the admissible pin sets;
* `omL` : the weight of a pinned node, `(1+b)^[(t, sh x) in P]` times the indicator of `{(t,x)}`;
* `GCp_le_coeff` : `GCp n t T Q` is at most the coefficient of `GCF n t T` at `pinsOf t Q`;
* `coeff_le_labelling` : a coefficient of `Rh * prod_(x in T) Sh` is at most the labelling sum;
* `GCp_le_labelled_gen` : the statement for `pinsOf t Q = P.filter (t <= date)` (the form the
  induction needs: the pin set shrinks with the date), with a horizon `N`: the node conditions
  are needed at dates `t < N` only and the bound is for `t + n <= N`;
* `GCp_le_labelled_hor` : the same for `pinsOf t Q = P`;
* `GCp_le_labelled` : the statement of `...OrdLab` (no horizon), verbatim.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
set_option linter.unusedSectionVars false
open Finset
open scoped Classical
noncomputable section

/-! ### The pins of a pin family -/

theorem mem_pinsOf {t n : ℕ} {Q : Fin (n + 1) → Finset Site} {p : Pin} :
    p ∈ pinsOf t Q ↔ ∃ i : Fin (n + 1), ∃ x ∈ Q i, (t + i.val, x) = p := by
  unfold pinsOf
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨i, _, hp⟩
    obtain ⟨x, hx, h⟩ := Finset.mem_image.mp hp
    exact ⟨i, x, hx, h⟩
  · rintro ⟨i, x, hx, h⟩
    exact ⟨i, Finset.mem_univ i, Finset.mem_image.mpr ⟨x, hx, h⟩⟩

theorem pinsOf_date {t n : ℕ} {Q : Fin (n + 1) → Finset Site} {p : Pin} (hp : p ∈ pinsOf t Q) :
    t ≤ p.1 := by
  obtain ⟨i, x, _, rfl⟩ := mem_pinsOf.mp hp
  exact Nat.le_add_right t i.val

theorem pinsOf_zero_mem {t n : ℕ} {Q : Fin (n + 1) → Finset Site} {x : Site} :
    (t, x) ∈ pinsOf t Q ↔ x ∈ Q 0 := by
  rw [mem_pinsOf]
  constructor
  · rintro ⟨i, y, hy, h⟩
    have h1 : t + i.val = t := congrArg Prod.fst h
    have h2 : y = x := congrArg Prod.snd h
    have hi : i = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
    rw [← h2, ← hi]
    exact hy
  · intro hx
    exact ⟨0, x, hx, by rw [Fin.val_zero, Nat.add_zero]⟩

theorem pinsOf_succ {t n : ℕ} (Q : Fin (n + 2) → Finset Site) :
    pinsOf t Q = (Q 0).image (fun x => ((t, x) : Pin)) ∪ pinsOf (t + 1) (Fin.tail Q) := by
  ext p
  rw [Finset.mem_union, mem_pinsOf, mem_pinsOf, Finset.mem_image]
  constructor
  · rintro ⟨i, x, hx, h⟩
    rcases Fin.eq_zero_or_eq_succ i with hi | ⟨j, hj⟩
    · subst hi
      refine Or.inl ⟨x, hx, ?_⟩
      rw [← h, Fin.val_zero, Nat.add_zero]
    · subst hj
      refine Or.inr ⟨j, x, hx, ?_⟩
      rw [← h, Fin.val_succ, Nat.add_assoc, Nat.add_comm 1 j.val]
  · rintro (⟨x, hx, h⟩ | ⟨j, x, hx, h⟩)
    · refine ⟨0, x, hx, ?_⟩
      rw [← h, Fin.val_zero, Nat.add_zero]
    · refine ⟨j.succ, x, hx, ?_⟩
      rw [← h, Fin.val_succ, Nat.add_assoc, Nat.add_comm 1 j.val]

theorem pinsOf_one_empty {t : ℕ} {Q : Fin 1 → Finset Site} (h : Q 0 = ∅) : pinsOf t Q = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun p hp => ?_
  obtain ⟨i, x, hx, _⟩ := mem_pinsOf.mp hp
  have hi : i = 0 := Fin.ext (by rw [Fin.val_zero]; have := i.isLt; omega)
  rw [hi, h] at hx
  exact Finset.notMem_empty x hx

/-! ### The potentials as set functions -/

/-- The node potential, cut down to the pin sets admissible at `(t, x)`: later pins and the pin
`(t, x)` itself. -/
def Sh (S : Finset Pin → ℕ → Site → ℚ) (t : ℕ) (x : Site) : SF Pin :=
  ⟨fun A => if (∀ p ∈ A, t < p.1 ∨ p = (t, x)) then S A t x else 0⟩

/-- The root potential, cut down to the sets of later pins. -/
def Rh (Rc : ℕ → ℕ → Finset Pin → ℚ) (n t : ℕ) : SF Pin :=
  ⟨fun B => if (∀ p ∈ B, t < p.1) then Rc n t B else 0⟩

/-- The weight of a pinned node. -/
def omL (P : Finset Pin) (b : ℕ → ℚ) (t : ℕ) (x : Site) : SF Pin :=
  SF.C ((1 + b t) ^ (if (t, sh x) ∈ P then 1 else 0)) * SF.X (t, x)

/-- The kid product of a node. -/
def Kh (q : ℚ) (r F : ℕ → ℚ) (S : Finset Pin → ℕ → Site → ℚ) (t : ℕ) (x : Site) : SF Pin :=
  ∏ c ∈ kids {x}, (1 + SF.C (pp q r F t) * Sh S (t + 1) c)

theorem Sh_coeff (S : Finset Pin → ℕ → Site → ℚ) (t : ℕ) (x : Site) (A : Finset Pin) :
    (Sh S t x).coeff A = if (∀ p ∈ A, t < p.1 ∨ p = (t, x)) then S A t x else 0 := rfl

theorem Rh_coeff (Rc : ℕ → ℕ → Finset Pin → ℚ) (n t : ℕ) (B : Finset Pin) :
    (Rh Rc n t).coeff B = if (∀ p ∈ B, t < p.1) then Rc n t B else 0 := rfl

section Lab
variable {q : ℚ} {r F : ℕ → ℚ} (hr : RatesOK q r F) (roots : ℕ → Finset Site) {a b : ℕ → ℚ}
  (P : Finset Pin) (S : Finset Pin → ℕ → Site → ℚ) (Rc : ℕ → ℕ → Finset Pin → ℚ)

theorem Sh_coeff_nonneg (hS0 : ∀ A t x, 0 ≤ S A t x) (t : ℕ) (x : Site) (A : Finset Pin) :
    0 ≤ (Sh S t x).coeff A := by
  rw [Sh_coeff]
  split_ifs
  · exact hS0 A t x
  · exact le_rfl

theorem Sh_nonneg (hS0 : ∀ A t x, 0 ≤ S A t x) (t : ℕ) (x : Site) : 0 ≤ Sh S t x :=
  SF.le_def.mpr fun A => Sh_coeff_nonneg S hS0 t x A

theorem Sh_coeff_le (hS0 : ∀ A t x, 0 ≤ S A t x) (t : ℕ) (x : Site) (A : Finset Pin) :
    (Sh S t x).coeff A ≤ S A t x := by
  rw [Sh_coeff]
  split_ifs
  · exact le_rfl
  · exact hS0 A t x

theorem Sh_coeff_late (t : ℕ) (x : Site) {A : Finset Pin} (h : ∀ p ∈ A, t < p.1) :
    (Sh S t x).coeff A = S A t x := by
  rw [Sh_coeff, if_pos (fun p hp => Or.inl (h p hp))]

theorem Sh_coeff_empty (t : ℕ) (x : Site) : (Sh S t x).coeff ∅ = S ∅ t x :=
  Sh_coeff_late S t x (fun p hp => absurd hp (Finset.notMem_empty p))

theorem Sh_supp (t : ℕ) (c : Site) : SF.Supp (fun p : Pin => t < p.1) (Sh S (t + 1) c) := by
  rintro A ⟨p, hp, hnp⟩
  rw [Sh_coeff, if_neg]
  intro hv
  rcases hv p hp with h | h
  · exact hnp (Nat.lt_of_succ_lt h)
  · rw [h] at hnp
    exact hnp (Nat.lt_succ_self t)

theorem Rh_coeff_nonneg (hRc0 : ∀ n t B, 0 ≤ Rc n t B) (n t : ℕ) (B : Finset Pin) :
    0 ≤ (Rh Rc n t).coeff B := by
  rw [Rh_coeff]
  split_ifs
  · exact hRc0 n t B
  · exact le_rfl

theorem Rh_nonneg (hRc0 : ∀ n t B, 0 ≤ Rc n t B) (n t : ℕ) : 0 ≤ Rh Rc n t :=
  SF.le_def.mpr fun B => Rh_coeff_nonneg Rc hRc0 n t B

theorem Rh_coeff_le (hRc0 : ∀ n t B, 0 ≤ Rc n t B) (n t : ℕ) (B : Finset Pin) :
    (Rh Rc n t).coeff B ≤ Rc n t B := by
  rw [Rh_coeff]
  split_ifs
  · exact le_rfl
  · exact hRc0 n t B

theorem Rh_supp (n t : ℕ) : SF.Supp (fun p : Pin => t < p.1) (Rh Rc n (t + 1)) := by
  rintro B ⟨p, hp, hnp⟩
  rw [Rh_coeff, if_neg]
  intro hv
  exact hnp (Nat.lt_of_succ_lt (hv p hp))

include hr

theorem U_nonneg (hS0 : ∀ A t x, 0 ≤ S A t x) (t : ℕ) (c : Site) :
    (0 : SF Pin) ≤ 1 + SF.C (pp q r F t) * Sh S (t + 1) c :=
  add_nonneg zero_le_one (mul_nonneg (SF.C_nonneg (hr.hpp t)) (Sh_nonneg S hS0 (t + 1) c))

theorem U_coeff_le (hS0 : ∀ A t x, 0 ≤ S A t x) (t : ℕ) (c : Site) (A : Finset Pin) :
    (1 + SF.C (pp q r F t) * Sh S (t + 1) c).coeff A ≤
      if A = ∅ then 1 + pp q r F t * S ∅ (t + 1) c else pp q r F t * S A (t + 1) c := by
  rw [SF.add_coeff, SF.one_coeff, SF.C_mul_coeff]
  by_cases hA : A = ∅
  · subst hA
    rw [if_pos rfl, if_pos rfl, Sh_coeff_empty]
  · rw [if_neg hA, if_neg hA, zero_add]
    exact mul_le_mul_of_nonneg_left (Sh_coeff_le S hS0 (t + 1) c A) (hr.hpp t)

theorem Kh_supp (t : ℕ) (x : Site) : SF.Supp (fun p : Pin => t < p.1) (Kh q r F S t x) :=
  SF.Supp.prod _ _ fun c _ =>
    SF.Supp.add (SF.Supp.one _) (SF.Supp.mul (SF.Supp.C _ _) (Sh_supp S t c))

theorem Kh_coeff_not_late (t : ℕ) (x : Site) {A : Finset Pin} (h : ¬ ∀ p ∈ A, t < p.1) :
    (Kh q r F S t x).coeff A = 0 := by
  refine Kh_supp hr S t x A ?_
  by_contra hcon
  exact h fun p hp => by
    by_contra hnp
    exact hcon ⟨p, hp, hnp⟩

theorem Kh_coeff_le (hS0 : ∀ A t x, 0 ≤ S A t x) (t : ℕ) (x : Site) (A : Finset Pin) :
    (Kh q r F S t x).coeff A ≤
      ∑ g ∈ (Fintype.piFinset fun _ : Site => A.powerset).filter (Splits x A),
        kidFac q r F S t x g := by
  refine le_trans (SF.prod_coeff_le (fun c => 1 + SF.C (pp q r F t) * Sh S (t + 1) c)
    (fun c => U_nonneg hr S hS0 t c) (kids {x}) A) ?_
  refine Finset.sum_le_sum fun g _ => ?_
  unfold kidFac
  exact Finset.prod_le_prod (fun c _ => SF.coeff_nonneg (U_nonneg hr S hS0 t c) _)
    (fun c _ => U_coeff_le hr S hS0 t c (g c))

theorem Kh_coeff_empty (t : ℕ) (x : Site) :
    (Kh q r F S t x).coeff ∅ = ∏ c ∈ kids {x}, (1 + pp q r F t * S ∅ (t + 1) c) := by
  unfold Kh
  rw [SF.prod_coeff_empty]
  refine Finset.prod_congr rfl fun c _ => ?_
  rw [SF.add_coeff, SF.one_coeff, if_pos rfl, SF.C_mul_coeff, Sh_coeff_empty]

/-! ### The hypotheses of `GCF_le`, coefficientwise -/

theorem lab_hRZ (hRc0 : ∀ n t B, 0 ≤ Rc n t B) (hRcZ : ∀ t, 1 ≤ Rc 0 t ∅) (t : ℕ) :
    (1 : SF Pin) ≤ Rh Rc 0 t := by
  refine SF.le_def.mpr fun B => ?_
  rw [SF.one_coeff]
  by_cases hB : B = ∅
  · subst hB
    rw [if_pos rfl, Rh_coeff, if_pos (fun p hp => absurd hp (Finset.notMem_empty p))]
    exact hRcZ t
  · rw [if_neg hB]
    exact Rh_coeff_nonneg Rc hRc0 0 t B

theorem lab_hHit (hS0 : ∀ A t x, 0 ≤ S A t x) (hHit : ∀ t x, x ∈ roots t → 1 + a t ≤ S ∅ t x)
    (t : ℕ) (x : Site) (hx : x ∈ roots t) : 1 + SF.C (a t) ≤ Sh S t x := by
  refine SF.le_def.mpr fun A => ?_
  rw [SF.add_coeff, SF.one_coeff, SF.C_coeff]
  by_cases hA : A = ∅
  · subst hA
    rw [if_pos rfl, if_pos rfl, Sh_coeff_empty]
    exact hHit t x hx
  · rw [if_neg hA, if_neg hA, add_zero]
    exact Sh_coeff_nonneg S hS0 t x A

theorem lab_hPin (N : ℕ) (hb : ∀ t, 0 ≤ b t) (hS0 : ∀ A t x, 0 ≤ S A t x)
    (hForced : ∀ t x (A : Finset Pin), t < N → x ∉ roots t → (t, x) ∈ P → (t, x) ∉ A →
      (∀ p ∈ A, t < p.1) →
      (1 + b t) ^ (if (t, sh x) ∈ P then 1 else 0) * bumpS (b t) (roots t) x *
        ∑ g ∈ (Fintype.piFinset fun _ : Site => A.powerset).filter (Splits x A), kidFac q r F S t x g
        ≤ S (insert (t, x) A) t x)
    (t : ℕ) (ht : t < N) (x : Site) (hxR : x ∉ roots t) (hxP : (t, x) ∈ P) :
    bumpA (SF.C (b t)) (roots t) x * (omL P b t x * Kh q r F S t x) ≤ Sh S t x := by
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
    · have hK := Kh_coeff_le hr S hS0 t x (A'.erase (t, x))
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
              (Kh q r F S t x).coeff (A'.erase (t, x)))
          ≤ bumpS (b t) (roots t) x * ((1 + b t) ^ (if (t, sh x) ∈ P then 1 else 0) *
              ∑ g ∈ (Fintype.piFinset fun _ : Site => (A'.erase (t, x)).powerset).filter
                (Splits x (A'.erase (t, x))), kidFac q r F S t x g) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hK hc0) hbu0
        _ = (1 + b t) ^ (if (t, sh x) ∈ P then 1 else 0) * bumpS (b t) (roots t) x *
              ∑ g ∈ (Fintype.piFinset fun _ : Site => (A'.erase (t, x)).powerset).filter
                (Splits x (A'.erase (t, x))), kidFac q r F S t x g := by ring
    · rw [Kh_coeff_not_late hr S t x hl, mul_zero, mul_zero]
      exact Sh_coeff_nonneg S hS0 t x A'
  · rw [if_neg hx, mul_zero, mul_zero]
    exact Sh_coeff_nonneg S hS0 t x A'

theorem lab_hEv (N : ℕ) (hb : ∀ t, 0 ≤ b t) (hS0 : ∀ A t x, 0 ≤ S A t x)
    (hEv : ∀ t x (A : Finset Pin), t < N → x ∉ roots t → (t, x) ∉ P → rootPartner (roots t) x →
      (∀ p ∈ A, t < p.1) →
      (1 + b t) * ∑ g ∈ (Fintype.piFinset fun _ : Site => A.powerset).filter (Splits x A),
        kidFac q r F S t x g ≤ S A t x)
    (t : ℕ) (ht : t < N) (x : Site) (hxR : x ∉ roots t) (hxP : (t, x) ∉ P)
    (hrp : sh x ∈ roots t ∨ ∃ y ∈ roots t, sh y = x) :
    (1 + SF.C (b t)) * Kh q r F S t x ≤ Sh S t x := by
  have e : (1 : SF Pin) + SF.C (b t) = SF.C (1 + b t) := by rw [map_add, map_one]
  refine SF.le_def.mpr fun A => ?_
  rw [e, SF.C_mul_coeff]
  by_cases hl : ∀ p ∈ A, t < p.1
  · rw [Sh_coeff_late S t x hl]
    exact le_trans (mul_le_mul_of_nonneg_left (Kh_coeff_le hr S hS0 t x A)
      (add_nonneg zero_le_one (hb t))) (hEv t x A ht hxR hxP hrp hl)
  · rw [Kh_coeff_not_late hr S t x hl, mul_zero]
    exact Sh_coeff_nonneg S hS0 t x A

theorem lab_hGen (N : ℕ) (hS0 : ∀ A t x, 0 ≤ S A t x)
    (hGenC : ∀ t x (A : Finset Pin), t < N → x ∉ roots t → (t, x) ∉ P → ¬ rootPartner (roots t) x →
      A ≠ ∅ → (∀ p ∈ A, t < p.1) →
      ∑ g ∈ (Fintype.piFinset fun _ : Site => A.powerset).filter (Splits x A), kidFac q r F S t x g
        ≤ S A t x)
    (hGen0 : ∀ t x, t < N → x ∉ roots t → (t, x) ∉ P → ¬ rootPartner (roots t) x →
      (∏ c ∈ kids {x}, (1 + pp q r F t * S ∅ (t + 1) c)) - 1 ≤ S ∅ t x)
    (t : ℕ) (ht : t < N) (x : Site) (hxR : x ∉ roots t) (hxP : (t, x) ∉ P)
    (hrp : ¬ (sh x ∈ roots t ∨ ∃ y ∈ roots t, sh y = x)) :
    Kh q r F S t x - 1 ≤ Sh S t x := by
  refine SF.le_def.mpr fun A => ?_
  rw [SF.sub_coeff, SF.one_coeff]
  by_cases hA : A = ∅
  · subst hA
    rw [if_pos rfl, Sh_coeff_empty, Kh_coeff_empty hr S t x]
    exact hGen0 t x ht hxR hxP hrp
  · rw [if_neg hA, sub_zero]
    by_cases hl : ∀ p ∈ A, t < p.1
    · rw [Sh_coeff_late S t x hl]
      exact le_trans (Kh_coeff_le hr S hS0 t x A) (hGenC t x A ht hxR hxP hrp hA hl)
    · rw [Kh_coeff_not_late hr S t x hl]
      exact Sh_coeff_nonneg S hS0 t x A

theorem rootK_coeff_le (hroot1 : ∀ t, (roots t).card ≤ 1) (hS0 : ∀ A t x, 0 ≤ S A t x)
    (t : ℕ) (B0 : Finset Pin) :
    (∏ x ∈ roots t, Kh q r F S t x).coeff B0 ≤
      ∑ g ∈ (Fintype.piFinset fun _ : Site => B0.powerset).filter (SplitsR (roots t) B0),
        ∏ x ∈ roots t, kidFac q r F S t x g := by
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
    rw [hρ]
    simp only [Finset.prod_singleton]
    exact Kh_coeff_le hr S hS0 t ρ B0

theorem lab_hRS (hroot1 : ∀ t, (roots t).card ≤ 1) (hS0 : ∀ A t x, 0 ≤ S A t x)
    (hRc0 : ∀ n t B, 0 ≤ Rc n t B)
    (hRcS : ∀ n t (B : Finset Pin), (∀ p ∈ B, t < p.1) →
      ∑ B0 ∈ B.powerset, ∑ g ∈ (Fintype.piFinset fun _ : Site => B0.powerset).filter
          (SplitsR (roots t) B0),
        (∏ x ∈ roots t, kidFac q r F S t x g) * Rc n (t + 1) (B \ B0) ≤ Rc (n + 1) t B)
    (n t : ℕ) :
    (∏ x ∈ roots t, Kh q r F S t x) * Rh Rc n (t + 1) ≤ Rh Rc (n + 1) t := by
  refine SF.le_def.mpr fun B => ?_
  by_cases hl : ∀ p ∈ B, t < p.1
  · rw [Rh_coeff, if_pos hl, SF.mul_coeff]
    refine le_trans (Finset.sum_le_sum fun B0 _ => ?_) (hRcS n t B hl)
    rw [← Finset.sum_mul]
    exact mul_le_mul (rootK_coeff_le hr roots S hroot1 hS0 t B0)
      (Rh_coeff_le Rc hRc0 n (t + 1) (B \ B0)) (Rh_coeff_nonneg Rc hRc0 n (t + 1) (B \ B0))
      (Finset.sum_nonneg fun g _ => Finset.prod_nonneg fun x _ =>
        Finset.prod_nonneg fun c _ => by
          split_ifs
          · exact add_nonneg zero_le_one (mul_nonneg (hr.hpp t) (hS0 _ _ _))
          · exact mul_nonneg (hr.hpp t) (hS0 _ _ _))
  · have hsupp : SF.Supp (fun p : Pin => t < p.1)
        ((∏ x ∈ roots t, Kh q r F S t x) * Rh Rc n (t + 1)) :=
      SF.Supp.mul (SF.Supp.prod _ _ fun x _ => Kh_supp hr S t x) (Rh_supp Rc n t)
    have hz : ((∏ x ∈ roots t, Kh q r F S t x) * Rh Rc n (t + 1)).coeff B = 0 := by
      refine hsupp B ?_
      by_contra hcon
      exact hl fun p hp => by
        by_contra hnp
        exact hcon ⟨p, hp, hnp⟩
    rw [hz]
    exact Rh_coeff_nonneg Rc hRc0 (n + 1) t B

/-! ### The pinned sum is a coefficient -/

omit hr in
theorem omProd_coeff (t : ℕ) (G : SF Pin) :
    ∀ (O : Finset Site) (Pt : Finset Pin), O.image (fun x => ((t, x) : Pin)) ⊆ Pt →
      ((∏ x ∈ O, omL P b t x) * G).coeff Pt =
        (∏ x ∈ O, (1 + b t) ^ (if (t, sh x) ∈ P then 1 else 0)) *
          G.coeff (Pt \ O.image (fun x => ((t, x) : Pin))) := by
  intro O
  induction O using Finset.induction_on with
  | empty =>
    intro Pt _
    rw [Finset.prod_empty, Finset.prod_empty, one_mul, one_mul, Finset.image_empty,
      Finset.sdiff_empty]
  | insert x O hx ih =>
    intro Pt hsub
    have hxP : (t, x) ∈ Pt :=
      hsub (Finset.mem_image.mpr ⟨x, Finset.mem_insert_self x O, rfl⟩)
    have hsub' : O.image (fun y => ((t, y) : Pin)) ⊆ Pt.erase (t, x) := by
      intro p hp
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hp
      refine Finset.mem_erase.mpr ⟨fun h => hx ?_, hsub (Finset.mem_image.mpr
        ⟨y, Finset.mem_insert_of_mem hy, rfl⟩)⟩
      have hyx : y = x := congrArg Prod.snd h
      rw [← hyx]
      exact hy
    have hset : Pt.erase (t, x) \ O.image (fun y => ((t, y) : Pin)) =
        Pt \ (insert x O).image (fun y => ((t, y) : Pin)) := by
      rw [Finset.image_insert, Finset.sdiff_insert, Finset.erase_sdiff_comm]
    rw [Finset.prod_insert hx, Finset.prod_insert hx, mul_assoc]
    unfold omL
    rw [mul_assoc, SF.C_mul_coeff, SF.X_mul_coeff, if_pos hxP]
    have ih' := ih (Pt.erase (t, x)) hsub'
    unfold omL at ih'
    rw [ih', hset, mul_assoc]

theorem GCp_le_coeff (ha : ∀ t, 0 ≤ a t) (hb : ∀ t, 0 ≤ b t) :
    ∀ (n t : ℕ) (T : Finset Site) (Q : Fin (n + 1) → Finset Site),
      pinsOf t Q = P.filter (fun p => t ≤ p.1) →
      GCp q r F roots a b n t T Q ≤
        (GCF roots (fun t x => (t, x) ∈ P) (fun t => (SF.C (a t) : SF Pin))
          (fun t => SF.C (b t)) (fun t => SF.C (pp q r F t)) (omL P b) n t T).coeff
          (pinsOf t Q) := by
  have ha1 : ∀ t, 0 ≤ 1 + a t := fun t => add_nonneg zero_le_one (ha t)
  have hb1 : ∀ t, 0 ≤ 1 + b t := fun t => add_nonneg zero_le_one (hb t)
  have hω0 : ∀ t x, (0 : SF Pin) ≤ omL P b t x := fun t x =>
    mul_nonneg (SF.C_nonneg (pow_nonneg (hb1 t) _)) (SF.X_nonneg _)
  have hnn : ∀ (n t : ℕ) (T : Finset Site) (A : Finset Pin),
      0 ≤ (GCF roots (fun t x => (t, x) ∈ P) (fun t => (SF.C (a t) : SF Pin))
        (fun t => SF.C (b t)) (fun t => SF.C (pp q r F t)) (omL P b) n t T).coeff A :=
    fun n t T A => SF.coeff_nonneg (GCF_nonneg roots (fun t x => (t, x) ∈ P) (omL P b)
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
    have hgate : gateP (roots t) (fun x => (t, x) ∈ P) T := by
      intro x _ _
      constructor
      · intro hx
        have h1 := hmemQ x hx
        rw [hQ] at h1
        exact (Finset.mem_filter.mp h1).1
      · intro hx
        have h1 : (t, x) ∈ pinsOf t Q := by
          rw [hQ]
          exact Finset.mem_filter.mpr ⟨hx, le_rfl⟩
        rw [hO]
        exact pinsOf_zero_mem.mp h1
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
              GCF roots (fun t x => (t, x) ∈ P) (fun t => (SF.C (a t) : SF Pin))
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
              GCF roots (fun t x => (t, x) ∈ P) (fun t => (SF.C (a t) : SF Pin))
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
      (if gateP (roots t) (fun x => (t, x) ∈ P) T then
        (1 + SF.C (a t) : SF Pin) ^ (T ∩ roots t).card *
          ((1 + SF.C (b t)) ^ rootPairs (roots t) T *
            ((∏ x ∈ ordNodes (roots t) T, omL P b t x) *
              ∑ T' ∈ (kids (T ∪ roots t)).powerset,
                if coreOK (roots t) T T' then
                  (SF.C (pp q r F t) : SF Pin) ^ T'.card *
                    GCF roots (fun t x => (t, x) ∈ P) (fun t => (SF.C (a t) : SF Pin))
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

omit hr in
theorem coeff_le_labelling (hS0 : ∀ A t x, 0 ≤ S A t x) (hRc0 : ∀ n t B, 0 ≤ Rc n t B)
    (n t : ℕ) (T : Finset Site) (Pt : Finset Pin) :
    (Rh Rc n t * ∏ x ∈ T, Sh S t x).coeff Pt ≤
      ∑ ℓ ∈ Fintype.piFinset (fun _ : Site => Pt.powerset), ∑ B ∈ Pt.powerset,
        if Labelling t Pt T ℓ B then (∏ x ∈ T, S (ℓ x) t x) * Rc n t B else 0 := by
  have hterm0 : ∀ (ℓ : Site → Finset Pin) (B : Finset Pin),
      0 ≤ (if Labelling t Pt T ℓ B then (∏ x ∈ T, S (ℓ x) t x) * Rc n t B else 0) := by
    intro ℓ B
    split_ifs
    · exact mul_nonneg (Finset.prod_nonneg fun x _ => hS0 _ _ _) (hRc0 n t B)
    · exact le_rfl
  calc (Rh Rc n t * ∏ x ∈ T, Sh S t x).coeff Pt
      = ∑ B ∈ Pt.powerset, (Rh Rc n t).coeff B * (∏ x ∈ T, Sh S t x).coeff (Pt \ B) :=
        SF.mul_coeff _ _ _
    _ ≤ ∑ B ∈ Pt.powerset, ∑ ℓ ∈ Fintype.piFinset (fun _ : Site => Pt.powerset),
          if Labelling t Pt T ℓ B then (∏ x ∈ T, S (ℓ x) t x) * Rc n t B else 0 := by
        refine Finset.sum_le_sum fun B hB => ?_
        have hBP : B ⊆ Pt := Finset.mem_powerset.mp hB
        calc (Rh Rc n t).coeff B * (∏ x ∈ T, Sh S t x).coeff (Pt \ B)
            ≤ (Rh Rc n t).coeff B *
                ∑ ℓ ∈ (Fintype.piFinset fun _ : Site => (Pt \ B).powerset).filter
                  (SplitOn T (Pt \ B)), ∏ x ∈ T, (Sh S t x).coeff (ℓ x) :=
              mul_le_mul_of_nonneg_left
                (SF.prod_coeff_le (fun x => Sh S t x) (fun x => Sh_nonneg S hS0 t x) T (Pt \ B))
                (Rh_coeff_nonneg Rc hRc0 n t B)
          _ = ∑ ℓ ∈ Fintype.piFinset (fun _ : Site => (Pt \ B).powerset),
                if SplitOn T (Pt \ B) ℓ then
                  (Rh Rc n t).coeff B * ∏ x ∈ T, (Sh S t x).coeff (ℓ x) else 0 := by
              rw [Finset.mul_sum, Finset.sum_filter]
          _ ≤ ∑ ℓ ∈ Fintype.piFinset (fun _ : Site => (Pt \ B).powerset),
                if Labelling t Pt T ℓ B then (∏ x ∈ T, S (ℓ x) t x) * Rc n t B else 0 := by
              refine Finset.sum_le_sum fun ℓ _ => ?_
              by_cases hSp : SplitOn T (Pt \ B) ℓ
              swap
              · rw [if_neg hSp]
                exact hterm0 ℓ B
              rw [if_pos hSp]
              by_cases hL : Labelling t Pt T ℓ B
              · rw [if_pos hL, mul_comm]
                exact mul_le_mul
                  (Finset.prod_le_prod (fun x _ => Sh_coeff_nonneg S hS0 t x _)
                    (fun x _ => Sh_coeff_le S hS0 t x _))
                  (Rh_coeff_le Rc hRc0 n t B) (Rh_coeff_nonneg Rc hRc0 n t B)
                  (Finset.prod_nonneg fun x _ => hS0 _ _ _)
              · rw [if_neg hL]
                by_cases hBl : ∀ p ∈ B, t < p.1
                swap
                · rw [Rh_coeff, if_neg hBl, zero_mul]
                by_cases hval : ∀ x ∈ T, ∀ p ∈ ℓ x, t < p.1 ∨ p = (t, x)
                · exfalso
                  apply hL
                  obtain ⟨hoff, hdis, hun⟩ := hSp
                  have hsubx : ∀ x ∈ T, ℓ x ⊆ Pt \ B := by
                    intro x hx
                    rw [← hun]
                    exact Finset.subset_biUnion_of_mem ℓ hx
                  refine ⟨hoff, fun x hx => (hsubx x hx).trans Finset.sdiff_subset, hBP, hdis,
                    fun x hx => Finset.disjoint_of_subset_left (hsubx x hx) Finset.sdiff_disjoint,
                    ?_, ?_, hBl⟩
                  · intro p hp
                    by_cases hpB : p ∈ B
                    · exact Or.inr hpB
                    · have h1 : p ∈ T.biUnion ℓ := by
                        rw [hun]
                        exact Finset.mem_sdiff.mpr ⟨hp, hpB⟩
                      obtain ⟨x, hx, hpx⟩ := Finset.mem_biUnion.mp h1
                      exact Or.inl ⟨x, hx, hpx⟩
                  · intro x hx p hp hpt
                    rcases hval x hx p hp with h | h
                    · rw [hpt] at h
                      exact absurd h (lt_irrefl t)
                    · rw [h]
                · have hex : ∃ x ∈ T, ¬ ∀ p ∈ ℓ x, t < p.1 ∨ p = (t, x) := by
                    by_contra hcon
                    exact hval fun x hx => by
                      by_contra h
                      exact hcon ⟨x, hx, h⟩
                  obtain ⟨x, hx, hbad⟩ := hex
                  have hz : (Sh S t x).coeff (ℓ x) = 0 := by rw [Sh_coeff, if_neg hbad]
                  rw [Finset.prod_eq_zero hx hz, mul_zero]
          _ ≤ ∑ ℓ ∈ Fintype.piFinset (fun _ : Site => Pt.powerset),
                if Labelling t Pt T ℓ B then (∏ x ∈ T, S (ℓ x) t x) * Rc n t B else 0 :=
              Finset.sum_le_sum_of_subset_of_nonneg
                (Fintype.piFinset_subset _ _ fun _ => Finset.powerset_mono.mpr Finset.sdiff_subset)
                (fun ℓ _ _ => hterm0 ℓ B)
    _ = ∑ ℓ ∈ Fintype.piFinset (fun _ : Site => Pt.powerset), ∑ B ∈ Pt.powerset,
          if Labelling t Pt T ℓ B then (∏ x ∈ T, S (ℓ x) t x) * Rc n t B else 0 :=
        Finset.sum_comm

/-! ### The labelled product form -/

/-- The labelled product form with the pin set shrinking with the date. -/
theorem GCp_le_labelled_gen (N : ℕ) (ha : ∀ t, 0 ≤ a t) (hb : ∀ t, 0 ≤ b t)
    (hroot1 : ∀ t, (roots t).card ≤ 1)
    (hS0 : ∀ A t x, 0 ≤ S A t x) (hRc0 : ∀ n t B, 0 ≤ Rc n t B)
    (hHit : ∀ t x, x ∈ roots t → 1 + a t ≤ S ∅ t x)
    (hForced : ∀ t x (A : Finset Pin), t < N → x ∉ roots t → (t, x) ∈ P → (t, x) ∉ A →
      (∀ p ∈ A, t < p.1) →
      (1 + b t) ^ (if (t, sh x) ∈ P then 1 else 0) * bumpS (b t) (roots t) x *
        ∑ g ∈ (Fintype.piFinset fun _ : Site => A.powerset).filter (Splits x A), kidFac q r F S t x g
        ≤ S (insert (t, x) A) t x)
    (hEv : ∀ t x (A : Finset Pin), t < N → x ∉ roots t → (t, x) ∉ P → rootPartner (roots t) x →
      (∀ p ∈ A, t < p.1) →
      (1 + b t) * ∑ g ∈ (Fintype.piFinset fun _ : Site => A.powerset).filter (Splits x A),
        kidFac q r F S t x g ≤ S A t x)
    (hGenC : ∀ t x (A : Finset Pin), t < N → x ∉ roots t → (t, x) ∉ P → ¬ rootPartner (roots t) x →
      A ≠ ∅ → (∀ p ∈ A, t < p.1) →
      ∑ g ∈ (Fintype.piFinset fun _ : Site => A.powerset).filter (Splits x A), kidFac q r F S t x g
        ≤ S A t x)
    (hGen0 : ∀ t x, t < N → x ∉ roots t → (t, x) ∉ P → ¬ rootPartner (roots t) x →
      (∏ c ∈ kids {x}, (1 + pp q r F t * S ∅ (t + 1) c)) - 1 ≤ S ∅ t x)
    (hRcZ : ∀ t, 1 ≤ Rc 0 t ∅)
    (hRcS : ∀ n t (B : Finset Pin), (∀ p ∈ B, t < p.1) →
      ∑ B0 ∈ B.powerset, ∑ g ∈ (Fintype.piFinset fun _ : Site => B0.powerset).filter
          (SplitsR (roots t) B0),
        (∏ x ∈ roots t, kidFac q r F S t x g) * Rc n (t + 1) (B \ B0) ≤ Rc (n + 1) t B)
    (n t : ℕ) (T : Finset Site) (Q : Fin (n + 1) → Finset Site) (htn : t + n ≤ N)
    (hQ : pinsOf t Q = P.filter (fun p => t ≤ p.1)) :
    GCp q r F roots a b n t T Q ≤
      ∑ ℓ ∈ Fintype.piFinset (fun _ : Site => (P.filter (fun p => t ≤ p.1)).powerset),
        ∑ B ∈ (P.filter (fun p => t ≤ p.1)).powerset,
          if Labelling t (P.filter (fun p => t ≤ p.1)) T ℓ B then
            (∏ x ∈ T, S (ℓ x) t x) * Rc n t B else 0 := by
  have hb1 : ∀ t, 0 ≤ 1 + b t := fun t => add_nonneg zero_le_one (hb t)
  have h1 := GCp_le_coeff hr roots P ha hb n t T Q hQ
  have h2 := SF.le_def.mp (GCF_le_hor roots (fun t x => (t, x) ∈ P)
    (a := fun t => (SF.C (a t) : SF Pin)) (b := fun t => SF.C (b t))
    (p := fun t => SF.C (pp q r F t)) (omL P b) (Sh S) (Rh Rc) N
    (fun t => SF.C_nonneg (ha t)) (fun t => SF.C_nonneg (hb t))
    (fun t => SF.C_nonneg (hr.hpp t))
    (fun t x => mul_nonneg (SF.C_nonneg (pow_nonneg (hb1 t) _)) (SF.X_nonneg _))
    hroot1 (fun t x => Sh_nonneg S hS0 t x) (fun n t => Rh_nonneg Rc hRc0 n t)
    (fun t => lab_hRZ hr Rc hRc0 hRcZ t)
    (fun n t => lab_hRS hr roots S Rc hroot1 hS0 hRc0 hRcS n t)
    (fun t x hx => lab_hHit hr roots S hS0 hHit t x hx)
    (fun t x ht hxR hxP => lab_hPin hr roots P S N hb hS0 hForced t ht x hxR hxP)
    (fun t x ht hxR hxP hrp => lab_hEv hr roots P S N hb hS0 hEv t ht x hxR hxP hrp)
    (fun t x ht hxR hxP hrp => lab_hGen hr roots P S N hS0 hGenC hGen0 t ht x hxR hxP hrp)
    n t T htn) (pinsOf t Q)
  have h3 := coeff_le_labelling S Rc hS0 hRc0 n t T (pinsOf t Q)
  rw [hQ] at h3
  rw [hQ] at h2
  rw [hQ] at h1
  exact le_trans h1 (le_trans h2 h3)

end Lab

/-- The labelled product form with horizon `N`. -/
theorem GCp_le_labelled_hor {q : ℚ} {r F : ℕ → ℚ} (hr : RatesOK q r F) (roots : ℕ → Finset Site)
    {a b : ℕ → ℚ} (ha : ∀ t, 0 ≤ a t) (hb : ∀ t, 0 ≤ b t) (hroot1 : ∀ t, (roots t).card ≤ 1)
    (N : ℕ) (P : Finset Pin) (S : Finset Pin → ℕ → Site → ℚ) (Rc : ℕ → ℕ → Finset Pin → ℚ)
    (hS0 : ∀ A t x, 0 ≤ S A t x) (hRc0 : ∀ n t B, 0 ≤ Rc n t B)
    (hHit : ∀ t x, x ∈ roots t → 1 + a t ≤ S ∅ t x)
    (hForced : ∀ t x (A : Finset Pin), t < N → x ∉ roots t → (t, x) ∈ P → (t, x) ∉ A →
      (∀ p ∈ A, t < p.1) →
      (1 + b t) ^ (if (t, sh x) ∈ P then 1 else 0) * bumpS (b t) (roots t) x *
        ∑ g ∈ (Fintype.piFinset fun _ : Site => A.powerset).filter (Splits x A), kidFac q r F S t x g
        ≤ S (insert (t, x) A) t x)
    (hEv : ∀ t x (A : Finset Pin), t < N → x ∉ roots t → (t, x) ∉ P → rootPartner (roots t) x →
      (∀ p ∈ A, t < p.1) →
      (1 + b t) * ∑ g ∈ (Fintype.piFinset fun _ : Site => A.powerset).filter (Splits x A),
        kidFac q r F S t x g ≤ S A t x)
    (hGenC : ∀ t x (A : Finset Pin), t < N → x ∉ roots t → (t, x) ∉ P → ¬ rootPartner (roots t) x →
      A ≠ ∅ → (∀ p ∈ A, t < p.1) →
      ∑ g ∈ (Fintype.piFinset fun _ : Site => A.powerset).filter (Splits x A), kidFac q r F S t x g
        ≤ S A t x)
    (hGen0 : ∀ t x, t < N → x ∉ roots t → (t, x) ∉ P → ¬ rootPartner (roots t) x →
      (∏ c ∈ kids {x}, (1 + pp q r F t * S ∅ (t + 1) c)) - 1 ≤ S ∅ t x)
    (hRcZ : ∀ t, 1 ≤ Rc 0 t ∅)
    (hRcS : ∀ n t (B : Finset Pin), (∀ p ∈ B, t < p.1) →
      ∑ B0 ∈ B.powerset, ∑ g ∈ (Fintype.piFinset fun _ : Site => B0.powerset).filter
          (SplitsR (roots t) B0),
        (∏ x ∈ roots t, kidFac q r F S t x g) * Rc n (t + 1) (B \ B0) ≤ Rc (n + 1) t B) :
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
  have h := GCp_le_labelled_gen hr roots P S Rc N ha hb hroot1 hS0 hRc0 hHit hForced hEv hGenC
    hGen0 hRcZ hRcS n t T Q htn (hQ.trans hP.symm)
  rw [hP] at h
  exact h

/-- The labelled product form without horizon, as first stated in `...OrdLab`. -/
theorem GCp_le_labelled {q : ℚ} {r F : ℕ → ℚ} (hr : RatesOK q r F) (roots : ℕ → Finset Site)
    {a b : ℕ → ℚ} (ha : ∀ t, 0 ≤ a t) (hb : ∀ t, 0 ≤ b t) (hroot1 : ∀ t, (roots t).card ≤ 1)
    (P : Finset Pin) (S : Finset Pin → ℕ → Site → ℚ) (Rc : ℕ → ℕ → Finset Pin → ℚ)
    (hS0 : ∀ A t x, 0 ≤ S A t x) (hRc0 : ∀ n t B, 0 ≤ Rc n t B)
    (hHit : ∀ t x, x ∈ roots t → 1 + a t ≤ S ∅ t x)
    (hForced : ∀ t x (A : Finset Pin), x ∉ roots t → (t, x) ∈ P → (t, x) ∉ A →
      (∀ p ∈ A, t < p.1) →
      (1 + b t) ^ (if (t, sh x) ∈ P then 1 else 0) * bumpS (b t) (roots t) x *
        ∑ g ∈ (Fintype.piFinset fun _ : Site => A.powerset).filter (Splits x A), kidFac q r F S t x g
        ≤ S (insert (t, x) A) t x)
    (hEv : ∀ t x (A : Finset Pin), x ∉ roots t → (t, x) ∉ P → rootPartner (roots t) x →
      (∀ p ∈ A, t < p.1) →
      (1 + b t) * ∑ g ∈ (Fintype.piFinset fun _ : Site => A.powerset).filter (Splits x A),
        kidFac q r F S t x g ≤ S A t x)
    (hGenC : ∀ t x (A : Finset Pin), x ∉ roots t → (t, x) ∉ P → ¬ rootPartner (roots t) x →
      A ≠ ∅ → (∀ p ∈ A, t < p.1) →
      ∑ g ∈ (Fintype.piFinset fun _ : Site => A.powerset).filter (Splits x A), kidFac q r F S t x g
        ≤ S A t x)
    (hGen0 : ∀ t x, x ∉ roots t → (t, x) ∉ P → ¬ rootPartner (roots t) x →
      (∏ c ∈ kids {x}, (1 + pp q r F t * S ∅ (t + 1) c)) - 1 ≤ S ∅ t x)
    (hRcZ : ∀ t, 1 ≤ Rc 0 t ∅)
    (hRcS : ∀ n t (B : Finset Pin), (∀ p ∈ B, t < p.1) →
      ∑ B0 ∈ B.powerset, ∑ g ∈ (Fintype.piFinset fun _ : Site => B0.powerset).filter
          (SplitsR (roots t) B0),
        (∏ x ∈ roots t, kidFac q r F S t x g) * Rc n (t + 1) (B \ B0) ≤ Rc (n + 1) t B) :
    ∀ (n t : ℕ) (T : Finset Site) (Q : Fin (n + 1) → Finset Site), pinsOf t Q = P →
      GCp q r F roots a b n t T Q ≤
        ∑ ℓ ∈ Fintype.piFinset (fun _ : Site => P.powerset), ∑ B ∈ P.powerset,
          if Labelling t P T ℓ B then (∏ x ∈ T, S (ℓ x) t x) * Rc n t B else 0 := by
  intro n t T Q hQ
  exact GCp_le_labelled_hor hr roots ha hb hroot1 (t + n) P S Rc hS0 hRc0 hHit
    (fun t x A _ => hForced t x A) (fun t x A _ => hEv t x A) (fun t x A _ => hGenC t x A)
    (fun t x _ => hGen0 t x) hRcZ hRcS n t T Q le_rfl hQ

#print axioms GCp_le_coeff
#print axioms coeff_le_labelling
#print axioms GCp_le_labelled_gen
#print axioms GCp_le_labelled_hor
#print axioms GCp_le_labelled
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
