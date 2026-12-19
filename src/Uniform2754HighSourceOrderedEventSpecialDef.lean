import Uniform2754HighSourceOrderedEventTau
import Uniform2754HighSourceOrderedEventBulkBridge
import Uniform2754HighSourceOrderedEventBulk
import Uniform2754HighSourceOrderedEventPairCount
/-!
The stopped special expectation `DUs` and its pointwise supersolution (amine).  Built and axiom-checked (standard axioms only).  No `sorry`.  Additive.

`DUs` is the event-product recursion `DU` of `...Tau` stopped at the first ORDINARY event: a date at which an open pair `(x, sh x)` (both in `Y union roots t`) has
no root among its two sites (`ordPairs > 0`) gets weight 0; root hits and bonds to the root are rewarded as in `DU` (`rootPairs`).
* `pairsOf_split` : `pairsOf (Y union R) = rootPairs R Y + ordPairs R Y`.
* `rootPairs_le_bump` : `(1+b)^(rootPairs R Y) <= prod over y in Y \ R of bumpS b R y` (at most one root, `b >= 0`), `bumpS = 1 + b` for a partner of a root.
* `prod_form` : `sum over Y' subset K of kmu p K Y' * prod_(c in Y') f c = prod_(c in K) (1 - p + p f c)` (Lemma B1 with Psi = 0).
* `DUs_le` (the pointwise supersolution): for site weights `S t x >= 1` and root factors `Gamma t >= 1` with
  `prod_(x in roots t) prod_(c in kids {x}) (1 + pp_t (S (t+1) c - 1)) <= Gamma t`, `1 + a t <= S t x` for a root site and
  `bumpS * prod_(c in kids {x}) (1 + pp_t (S (t+1) c - 1)) <= S t x` for a non-root site:
  `DUs n t Y <= Cg Gamma n t * prod_(x in Y) S t x`, with `Cg Gamma n t = prod_(s < n) Gamma (t + s)`.
Ordinary pairs may be dropped because the stopped chain gives them weight 0 (so the 'ordinary antipodal pair' obstruction does not arise inside `DUs`).
Rule used: no `congr` on sums over `Site`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

theorem one_le_prod_sd {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → ℚ) (h : ∀ i ∈ s, 1 ≤ f i) :
    1 ≤ ∏ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    nlinarith

theorem prod_le_of_subset_sd {ι : Type} (s t : Finset ι) (hst : s ⊆ t) (f : ι → ℚ)
    (h : ∀ i ∈ t, 1 ≤ f i) : ∏ i ∈ s, f i ≤ ∏ i ∈ t, f i :=
  Finset.prod_le_prod_of_subset_of_one_le hst (fun i hi => by linarith [h i (hst hi)])
    (fun i hi _ => h i hi)

/-- Pairs `(x, sh x)` in `Y union R` with a root endpoint. -/
def rootPairs (R Y : Finset Site) : ℕ :=
  ((Y ∪ R).filter fun x => sh x ∈ Y ∪ R ∧ (x ∈ R ∨ sh x ∈ R)).card

/-- Pairs `(x, sh x)` in `Y union R` with no root endpoint (the ordinary events). -/
def ordPairs (R Y : Finset Site) : ℕ :=
  ((Y ∪ R).filter fun x => sh x ∈ Y ∪ R ∧ (x ∉ R ∧ sh x ∉ R)).card

theorem pairsOf_split (R Y : Finset Site) : pairsOf (Y ∪ R) = rootPairs R Y + ordPairs R Y := by
  unfold pairsOf rootPairs ordPairs
  have h := Finset.card_filter_add_card_filter_not
    (s := (Y ∪ R).filter fun x => sh x ∈ Y ∪ R) (fun x => x ∈ R ∨ sh x ∈ R)
  rw [Finset.filter_filter, Finset.filter_filter] at h
  have e : ((Y ∪ R).filter fun x => sh x ∈ Y ∪ R ∧ ¬(x ∈ R ∨ sh x ∈ R)) =
      ((Y ∪ R).filter fun x => sh x ∈ Y ∪ R ∧ (x ∉ R ∧ sh x ∉ R)) :=
    Finset.filter_congr (fun x _ => and_congr_right fun _ => not_or)
  rw [e] at h
  exact h.symm

theorem sh_ne_self (x : Site) : sh x ≠ x := by
  intro h
  have h1 := congrArg Fin.val h
  have hx := x.isLt
  simp only [sh] at h1
  omega

theorem sh_sh_ne (x : Site) : sh (sh x) ≠ x := by
  intro h
  have h1 := congrArg Fin.val h
  have hx := x.isLt
  simp only [sh] at h1
  omega

/-- The bond bump of a site that is a partner of a root. -/
def bumpS (b : ℚ) (R : Finset Site) (x : Site) : ℚ :=
  if sh x ∈ R ∨ ∃ y ∈ R, sh y = x then 1 + b else 1

theorem one_le_bumpS {b : ℚ} (hb : 0 ≤ b) (R : Finset Site) (x : Site) : 1 ≤ bumpS b R x := by
  unfold bumpS
  split_ifs
  · linarith
  · exact le_rfl

theorem rootPairs_le_bump (b : ℚ) (hb : 0 ≤ b) (R Y : Finset Site) (hR : R.card ≤ 1) :
    (1 + b) ^ rootPairs R Y ≤ ∏ y ∈ Y \ R, bumpS b R y := by
  set P := (Y ∪ R).filter (fun x => sh x ∈ Y ∪ R ∧ (x ∈ R ∨ sh x ∈ R)) with hP
  have hcard : rootPairs R Y = P.card := rfl
  have hone : ∀ x ∈ R, ∀ y ∈ R, x = y := fun x hx y hy => Finset.card_le_one.mp hR x hx y hy
  let yf : Site → Site := fun x => if x ∈ R then sh x else x
  have hmaps : ∀ x ∈ P, yf x ∈ Y \ R := by
    intro x hx
    rw [hP, Finset.mem_filter] at hx
    obtain ⟨hxZ, hsZ, hcase⟩ := hx
    by_cases hxR : x ∈ R
    · have hsR : sh x ∉ R := fun h => sh_ne_self x (hone _ h _ hxR)
      have hsY : sh x ∈ Y := by
        rcases Finset.mem_union.mp hsZ with h | h
        · exact h
        · exact absurd h hsR
      show (if x ∈ R then sh x else x) ∈ Y \ R
      rw [if_pos hxR]
      exact Finset.mem_sdiff.mpr ⟨hsY, hsR⟩
    · have hxY : x ∈ Y := by
        rcases Finset.mem_union.mp hxZ with h | h
        · exact h
        · exact absurd h hxR
      show (if x ∈ R then sh x else x) ∈ Y \ R
      rw [if_neg hxR]
      exact Finset.mem_sdiff.mpr ⟨hxY, hxR⟩
  have hinj : Set.InjOn yf (P : Set Site) := by
    intro x hx x' hx' hxx
    have hx1 := Finset.mem_coe.mp hx
    have hx2 := Finset.mem_coe.mp hx'
    rw [hP, Finset.mem_filter] at hx1 hx2
    by_cases h1 : x ∈ R <;> by_cases h2 : x' ∈ R
    · have e : sh x = sh x' := by
        have := hxx
        simp only [yf, if_pos h1, if_pos h2] at this
        exact this
      exact sh_inj e
    · have e : sh x = x' := by
        have := hxx
        simp only [yf, if_pos h1, if_neg h2] at this
        exact this
      have h3 : sh x' ∈ R := by
        rcases hx2.2.2 with h | h
        · exact absurd h h2
        · exact h
      rw [← e] at h3
      exact absurd (hone _ h3 _ h1) (sh_sh_ne x)
    · have e : x = sh x' := by
        have := hxx
        simp only [yf, if_neg h1, if_pos h2] at this
        exact this
      have h3 : sh x ∈ R := by
        rcases hx1.2.2 with h | h
        · exact absurd h h1
        · exact h
      rw [e] at h3
      exact absurd (hone _ h3 _ h2) (sh_sh_ne x')
    · have := hxx
      simp only [yf, if_neg h1, if_neg h2] at this
      exact this
  have hbump : ∀ x ∈ P, 1 + b ≤ bumpS b R (yf x) := by
    intro x hx
    rw [hP, Finset.mem_filter] at hx
    obtain ⟨hxZ, hsZ, hcase⟩ := hx
    by_cases hxR : x ∈ R
    · have : bumpS b R (sh x) = 1 + b := by
        unfold bumpS
        rw [if_pos (Or.inr ⟨x, hxR, rfl⟩)]
      show 1 + b ≤ bumpS b R (if x ∈ R then sh x else x)
      rw [if_pos hxR, this]
    · have hsR : sh x ∈ R := by
        rcases hcase with h | h
        · exact absurd h hxR
        · exact h
      have : bumpS b R x = 1 + b := by
        unfold bumpS
        rw [if_pos (Or.inl hsR)]
      show 1 + b ≤ bumpS b R (if x ∈ R then sh x else x)
      rw [if_neg hxR, this]
  calc (1 + b) ^ rootPairs R Y = ∏ x ∈ P, (1 + b) := by rw [hcard, Finset.prod_const]
    _ ≤ ∏ x ∈ P, bumpS b R (yf x) :=
        Finset.prod_le_prod (fun _ _ => by linarith) hbump
    _ = ∏ y ∈ P.image yf, bumpS b R y := (Finset.prod_image hinj).symm
    _ ≤ ∏ y ∈ Y \ R, bumpS b R y :=
        prod_le_of_subset_sd _ _ (Finset.image_subset_iff.mpr hmaps) _
          (fun y _ => one_le_bumpS hb R y)

/-- Lemma B1 with no pair term: the kid measure of a product of site weights. -/
theorem prod_form (p : ℚ) (K : Finset Site) (f : Site → ℚ) :
    ∑ Y' ∈ K.powerset, kmu p K Y' * ∏ c ∈ Y', f c = ∏ c ∈ K, (1 - p + p * f c) := by
  have h := Finset.prod_add (fun c => p * f c) (fun _ => (1 - p)) K
  have e : ∏ c ∈ K, (1 - p + p * f c) = ∏ c ∈ K, (p * f c + (1 - p)) :=
    Finset.prod_congr rfl fun c _ => by ring
  rw [e, h]
  refine Finset.sum_congr rfl fun Y' _ => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const]
  unfold kmu
  ring

theorem kids_eq_biUnion (Z : Finset Site) : kids Z = Z.biUnion (fun x => kids {x}) := by
  ext c
  rw [mem_kids, Finset.mem_biUnion]
  constructor
  · rintro ⟨x, hx, b, hb⟩
    exact ⟨x, hx, (mem_kids {x} c).mpr ⟨x, Finset.mem_singleton_self x, b, hb⟩⟩
  · rintro ⟨x, hx, hc⟩
    obtain ⟨x', hx', b, hb⟩ := (mem_kids _ _).mp hc
    rw [Finset.mem_singleton] at hx'
    subst hx'
    exact ⟨_, hx, b, hb⟩

theorem prod_biUnion_le {ι : Type} [DecidableEq ι] (s : Finset ι) (g : ι → Finset Site)
    (f : Site → ℚ) (hf : ∀ c, 1 ≤ f c) :
    ∏ c ∈ s.biUnion g, f c ≤ ∏ x ∈ s, ∏ c ∈ g x, f c := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.prod_insert ha]
    have e := Finset.prod_union_inter (s₁ := g a) (s₂ := s.biUnion g) (f := f)
    have h2 : 1 ≤ ∏ c ∈ g a ∩ s.biUnion g, f c := one_le_prod_sd _ _ fun i _ => hf i
    have h3 : 0 ≤ ∏ c ∈ g a ∪ s.biUnion g, f c :=
      Finset.prod_nonneg fun i _ => by linarith [hf i]
    have h1 : ∏ c ∈ g a ∪ s.biUnion g, f c ≤ (∏ c ∈ g a, f c) * ∏ c ∈ s.biUnion g, f c := by
      nlinarith
    have h4 : 0 ≤ ∏ c ∈ g a, f c := Finset.prod_nonneg fun i _ => by linarith [hf i]
    exact le_trans h1 (mul_le_mul_of_nonneg_left ih h4)

/-- The product of root factors. -/
def Cg (Γ : ℕ → ℚ) : ℕ → ℕ → ℚ
  | 0, _ => 1
  | n + 1, t => Γ t * Cg Γ n (t + 1)

/-- The event product stopped at the first ordinary event. -/
def DUs (q : ℚ) (r F : ℕ → ℚ) (roots : ℕ → Finset Site) (a b : ℕ → ℚ) :
    ℕ → ℕ → Finset Site → ℚ
  | 0, t, Y => (1 + a t) ^ (Y ∩ roots t).card
  | n + 1, t, Y =>
      if ordPairs (roots t) Y = 0 then
        (1 + a t) ^ (Y ∩ roots t).card * ((1 + b t) ^ rootPairs (roots t) Y *
          Estep q r F roots t Y (fun Y' => DUs q r F roots a b n (t + 1) Y'))
      else 0

section SS
variable {q : ℚ} {r F : ℕ → ℚ} (hr : RatesOK q r F) (roots : ℕ → Finset Site) {a b : ℕ → ℚ}
  (S : ℕ → Site → ℚ) (Γ : ℕ → ℚ)
include hr

theorem DUs_nonneg (ha : ∀ t, 0 ≤ a t) (hb : ∀ t, 0 ≤ b t) :
    ∀ (n t : ℕ) (Y : Finset Site), 0 ≤ DUs q r F roots a b n t Y := by
  intro n
  induction n with
  | zero =>
    intro t Y
    exact pow_nonneg (by linarith [ha t]) _
  | succ n ih =>
    intro t Y
    show 0 ≤ (if ordPairs (roots t) Y = 0 then
        (1 + a t) ^ (Y ∩ roots t).card * ((1 + b t) ^ rootPairs (roots t) Y *
          Estep q r F roots t Y (fun Y' => DUs q r F roots a b n (t + 1) Y')) else 0)
    split_ifs
    · have hp0 : 0 ≤ pp q r F t := hr.hpp t
      have hp1 : pp q r F t ≤ 1 := pp_le_one hr t
      have hE : 0 ≤ Estep q r F roots t Y (fun Y' => DUs q r F roots a b n (t + 1) Y') := by
        rw [Estep_eq_kmu q r F roots t Y _ (hr.hκ t)]
        exact Finset.sum_nonneg fun Y' _ =>
          mul_nonneg (kmu_nonneg hp0 hp1 _ Y') (ih (t + 1) Y')
      exact mul_nonneg (pow_nonneg (by linarith [ha t]) _)
        (mul_nonneg (pow_nonneg (by linarith [hb t]) _) hE)
    · exact le_rfl

theorem DUs_le (ha : ∀ t, 0 ≤ a t) (hb : ∀ t, 0 ≤ b t) (hroot1 : ∀ t, (roots t).card ≤ 1)
    (hS1 : ∀ t x, 1 ≤ S t x) (hΓ1 : ∀ t, 1 ≤ Γ t)
    (hGam : ∀ t, ∏ x ∈ roots t, ∏ c ∈ kids {x}, (1 + pp q r F t * (S (t + 1) c - 1)) ≤ Γ t)
    (hHit : ∀ t x, x ∈ roots t → 1 + a t ≤ S t x)
    (hOrd : ∀ t x, x ∉ roots t → bumpS (b t) (roots t) x *
      ∏ c ∈ kids {x}, (1 + pp q r F t * (S (t + 1) c - 1)) ≤ S t x) :
    ∀ (n t : ℕ) (Y : Finset Site),
      DUs q r F roots a b n t Y ≤ Cg Γ n t * ∏ x ∈ Y, S t x := by
  have hCg : ∀ n t, 1 ≤ Cg Γ n t := by
    intro n
    induction n with
    | zero => intro t; simp [Cg]
    | succ n ih =>
      intro t
      show 1 ≤ Γ t * Cg Γ n (t + 1)
      exact one_le_mul_of_one_le_of_one_le (hΓ1 t) (ih (t + 1))
  have hSpos : ∀ t (Y : Finset Site), 1 ≤ ∏ x ∈ Y, S t x :=
    fun t Y => one_le_prod_sd _ _ fun x _ => hS1 t x
  intro n
  induction n with
  | zero =>
    intro t Y
    show (1 + a t) ^ (Y ∩ roots t).card ≤ 1 * ∏ x ∈ Y, S t x
    rw [one_mul]
    have h1 : (1 + a t) ^ (Y ∩ roots t).card = ∏ x ∈ Y ∩ roots t, (1 + a t) := by
      rw [Finset.prod_const]
    rw [h1]
    calc ∏ x ∈ Y ∩ roots t, (1 + a t) ≤ ∏ x ∈ Y ∩ roots t, S t x :=
          Finset.prod_le_prod (fun _ _ => by linarith [ha t])
            (fun x hx => hHit t x (Finset.mem_inter.mp hx).2)
      _ ≤ ∏ x ∈ Y, S t x :=
          prod_le_of_subset_sd _ _ Finset.inter_subset_left _ (fun x _ => hS1 t x)
  | succ n ih =>
    intro t Y
    show (if ordPairs (roots t) Y = 0 then
        (1 + a t) ^ (Y ∩ roots t).card * ((1 + b t) ^ rootPairs (roots t) Y *
          Estep q r F roots t Y (fun Y' => DUs q r F roots a b n (t + 1) Y')) else 0) ≤
        Cg Γ (n + 1) t * ∏ x ∈ Y, S t x
    split_ifs with hord
    · -- the kid step
      set Rt := roots t with hRt
      set K := kids (Y ∪ Rt) with hK
      set p := pp q r F t with hp
      have hp0 : 0 ≤ p := hr.hpp t
      have hp1 : p ≤ 1 := pp_le_one hr t
      have hfac : ∀ c, 1 ≤ 1 + p * (S (t + 1) c - 1) := fun c => by
        have := hS1 (t + 1) c
        nlinarith [mul_nonneg hp0 (sub_nonneg.mpr this)]
      -- step A : the expected next-date weight
      have hE : Estep q r F roots t Y (fun Y' => DUs q r F roots a b n (t + 1) Y') ≤
          Cg Γ n (t + 1) * ∏ c ∈ K, (1 + p * (S (t + 1) c - 1)) := by
        rw [Estep_eq_kmu q r F roots t Y _ (hr.hκ t)]
        calc ∑ Y' ∈ K.powerset, kmu p K Y' * DUs q r F roots a b n (t + 1) Y'
            ≤ ∑ Y' ∈ K.powerset, kmu p K Y' * (Cg Γ n (t + 1) * ∏ c ∈ Y', S (t + 1) c) :=
              Finset.sum_le_sum fun Y' _ =>
                mul_le_mul_of_nonneg_left (ih (t + 1) Y') (kmu_nonneg hp0 hp1 K Y')
          _ = Cg Γ n (t + 1) * ∑ Y' ∈ K.powerset, kmu p K Y' * ∏ c ∈ Y', S (t + 1) c := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun Y' _ => by ring
          _ = Cg Γ n (t + 1) * ∏ c ∈ K, (1 - p + p * S (t + 1) c) := by
              rw [prod_form p K (fun c => S (t + 1) c)]
          _ = Cg Γ n (t + 1) * ∏ c ∈ K, (1 + p * (S (t + 1) c - 1)) := by
              refine congrArg (Cg Γ n (t + 1) * ·) (Finset.prod_congr rfl fun c _ => by ring)
      -- step B : the kids are covered by the kids of the sites
      have hB : ∏ c ∈ K, (1 + p * (S (t + 1) c - 1)) ≤
          ∏ x ∈ Y ∪ Rt, ∏ c ∈ kids {x}, (1 + p * (S (t + 1) c - 1)) := by
        rw [hK, kids_eq_biUnion]
        exact prod_biUnion_le _ _ _ hfac
      -- step C : split the sites into roots and non-roots
      have hZ : Y ∪ Rt = (Y \ Rt) ∪ Rt := (Finset.sdiff_union_self_eq_union).symm
      have hdisj : Disjoint (Y \ Rt) Rt := Finset.sdiff_disjoint
      have hγ1 : ∀ x, 1 ≤ ∏ c ∈ kids {x}, (1 + p * (S (t + 1) c - 1)) :=
        fun x => one_le_prod_sd _ _ fun c _ => hfac c
      have hC : ∏ x ∈ Y ∪ Rt, ∏ c ∈ kids {x}, (1 + p * (S (t + 1) c - 1)) ≤
          Γ t * ∏ x ∈ Y \ Rt, ∏ c ∈ kids {x}, (1 + p * (S (t + 1) c - 1)) := by
        calc ∏ x ∈ Y ∪ Rt, ∏ c ∈ kids {x}, (1 + p * (S (t + 1) c - 1))
            = (∏ x ∈ Y \ Rt, ∏ c ∈ kids {x}, (1 + p * (S (t + 1) c - 1))) *
              ∏ x ∈ Rt, ∏ c ∈ kids {x}, (1 + p * (S (t + 1) c - 1)) := by
              rw [hZ, Finset.prod_union hdisj]
          _ ≤ (∏ x ∈ Y \ Rt, ∏ c ∈ kids {x}, (1 + p * (S (t + 1) c - 1))) * Γ t :=
              mul_le_mul_of_nonneg_left (hGam t)
                (Finset.prod_nonneg fun x _ => by linarith [hγ1 x])
          _ = Γ t * ∏ x ∈ Y \ Rt, ∏ c ∈ kids {x}, (1 + p * (S (t + 1) c - 1)) := mul_comm _ _
      -- step D : the reward
      have hD1 : (1 + a t) ^ (Y ∩ Rt).card ≤ ∏ x ∈ Y ∩ Rt, S t x := by
        rw [← Finset.prod_const]
        exact Finset.prod_le_prod (fun _ _ => by linarith [ha t])
          (fun x hx => hHit t x (Finset.mem_inter.mp hx).2)
      have hD2 : (1 + b t) ^ rootPairs Rt Y ≤ ∏ y ∈ Y \ Rt, bumpS (b t) Rt y :=
        rootPairs_le_bump (b t) (hb t) Rt Y (hroot1 t)
      have hD3 : ∏ y ∈ Y \ Rt, bumpS (b t) Rt y * ∏ c ∈ kids {y}, (1 + p * (S (t + 1) c - 1)) ≤
          ∏ y ∈ Y \ Rt, S t y := by
        refine Finset.prod_le_prod (fun y _ => ?_) (fun y hy => ?_)
        · exact mul_nonneg (by linarith [one_le_bumpS (hb t) Rt y]) (by linarith [hγ1 y])
        · exact hOrd t y (Finset.mem_sdiff.mp hy).2
      have hD4 : ∏ y ∈ Y \ Rt, bumpS (b t) Rt y * ∏ c ∈ kids {y}, (1 + p * (S (t + 1) c - 1)) =
          (∏ y ∈ Y \ Rt, bumpS (b t) Rt y) *
            ∏ y ∈ Y \ Rt, ∏ c ∈ kids {y}, (1 + p * (S (t + 1) c - 1)) :=
        Finset.prod_mul_distrib
      have hsplit : ∏ x ∈ Y, S t x = (∏ x ∈ Y ∩ Rt, S t x) * ∏ x ∈ Y \ Rt, S t x :=
        (Finset.prod_inter_mul_prod_diff Y Rt (fun x => S t x)).symm
      -- assemble
      have hEn : 0 ≤ Estep q r F roots t Y (fun Y' => DUs q r F roots a b n (t + 1) Y') := by
        rw [Estep_eq_kmu q r F roots t Y _ (hr.hκ t)]
        exact Finset.sum_nonneg fun Y' _ =>
          mul_nonneg (kmu_nonneg hp0 hp1 K Y') (DUs_nonneg hr roots ha hb n (t + 1) Y')
      have hcn : 0 ≤ Cg Γ n (t + 1) := by linarith [hCg n (t + 1)]
      have hb1 : 0 ≤ ∏ y ∈ Y \ Rt, bumpS (b t) Rt y :=
        Finset.prod_nonneg fun y _ => by linarith [one_le_bumpS (hb t) Rt y]
      have hg1 : 0 ≤ ∏ x ∈ Y \ Rt, ∏ c ∈ kids {x}, (1 + p * (S (t + 1) c - 1)) :=
        Finset.prod_nonneg fun x _ => by linarith [hγ1 x]
      have hs1 : 0 ≤ ∏ x ∈ Y ∩ Rt, S t x := Finset.prod_nonneg fun x _ => by linarith [hS1 t x]
      have hΓ0 : 0 ≤ Γ t := by linarith [hΓ1 t]
      have hrew : (1 + a t) ^ (Y ∩ Rt).card * (1 + b t) ^ rootPairs Rt Y ≤
          (∏ x ∈ Y ∩ Rt, S t x) * ∏ y ∈ Y \ Rt, bumpS (b t) Rt y :=
        mul_le_mul hD1 hD2 (pow_nonneg (by linarith [hb t]) _) hs1
      calc (1 + a t) ^ (Y ∩ Rt).card * ((1 + b t) ^ rootPairs Rt Y *
            Estep q r F roots t Y (fun Y' => DUs q r F roots a b n (t + 1) Y'))
          = ((1 + a t) ^ (Y ∩ Rt).card * (1 + b t) ^ rootPairs Rt Y) *
            Estep q r F roots t Y (fun Y' => DUs q r F roots a b n (t + 1) Y') := by ring
        _ ≤ ((∏ x ∈ Y ∩ Rt, S t x) * ∏ y ∈ Y \ Rt, bumpS (b t) Rt y) *
            (Cg Γ n (t + 1) * (Γ t * ∏ x ∈ Y \ Rt, ∏ c ∈ kids {x}, (1 + p * (S (t + 1) c - 1)))) := by
              refine mul_le_mul hrew (le_trans hE (mul_le_mul_of_nonneg_left (le_trans hB hC) hcn)) hEn ?_
              exact mul_nonneg hs1 hb1
        _ = (Γ t * Cg Γ n (t + 1)) * ((∏ x ∈ Y ∩ Rt, S t x) *
            ((∏ y ∈ Y \ Rt, bumpS (b t) Rt y) *
              ∏ x ∈ Y \ Rt, ∏ c ∈ kids {x}, (1 + p * (S (t + 1) c - 1)))) := by ring
        _ ≤ (Γ t * Cg Γ n (t + 1)) * ((∏ x ∈ Y ∩ Rt, S t x) * ∏ y ∈ Y \ Rt, S t y) := by
              rw [← hD4]
              exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hD3 hs1)
                (mul_nonneg hΓ0 hcn)
        _ = Cg Γ (n + 1) t * ∏ x ∈ Y, S t x := by
              rw [hsplit]
              rfl
    · exact mul_nonneg (by linarith [hCg (n + 1) t]) (by linarith [hSpos t Y])

end SS

#print axioms pairsOf_split
#print axioms rootPairs_le_bump
#print axioms prod_form
#print axioms DUs_nonneg
#print axioms DUs_le
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
