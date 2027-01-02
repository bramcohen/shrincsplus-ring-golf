import SignLogCapMomentCylinder2752
import Uniform2752DrawCount

/-! # HT0 / HT1 / HT2 Stage-Coupling Proofs (`CERT.3.2.6.2–4`, Module 2)

Implements §2.2 of `docs/reduction/Carbon3StageCoupling.md`:
* **§1 (`expect_resMod_le`, `expect_residue_density_le`, `expect_resTree_density_le`)**:
  unconditional residue-density bound for non-power-of-two moduli `1 ≤ m ≤ 512` over 120-bit
  uniform answer slices, accumulating `(1 + 1 / 2^110)^G ≤ htResidueDensity` for `G ≤ 1023 * 21976`.
* **§2 (`TreeSite`, `AnsTree`, `ResTree`, `WShape`, `levels_ideal_moment_le`,
  `levels_root_step_le`)**: structural induction on `Uniform2752.Salt.Levels` bounding the
  exponential moment of the ideal tree search cost `WShape` by `Uniform2752.Salt.step`.
* **§3 (`ht_screened_mean`, `ht_cylinder_couple_le`, `ht0_hcouple_concrete`,
  `ht1_hcouple_concrete`, `ht2_hcouple_concrete`)**: combines `expect_cyl_factor`,
  `expect_ordinal_coupled_le`, `ex_tries`, `expect_resTree_density_le`, and `levels_root_step_le`
  to discharge `hcouple` for `HT0`, `HT1`, and `HT2` with `b := htResidueDensity`.
-/

namespace Alias29.U2752.LogCap.Price
open ShrincsGolf OracleComp Alias29.Contest Alias29.SearchCost
open ShrincsGolfCandidate.Match
open Uniform2752.Digest (Mark History Place)
open Uniform2752.ChildRepair
open Uniform2752.Trees (Shape)
open Uniform2752.Salt (Tape reach G step Levels)
open Uniform2752.CountScreen (data newCT)
open Uniform2752.CountScreen.Draw (accept layer screened_card)
open Uniform2753.CountScreen.Rates (hits)
open Uniform2754.Calls (Width)
open Finset
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
open Classical

/-! ## 1. Product residue-density lemma (`expect_residue_density_le`) -/

/-- Residue of the low 120 bits of a 256-bit answer modulo `m > 0`. -/
def resMod (m : ℕ) (hm : 0 < m) (a : BitVec 256) : Fin m :=
  ⟨(a.toNat % 2 ^ 120) % m, Nat.mod_lt _ hm⟩

private theorem card_mod_le (N m : ℕ) (hm : 0 < m) (r : Fin m) :
    ((Finset.range N).filter fun x => x % m = r.val).card ≤ N / m + 1 := by
  have hinj : Set.InjOn (fun x => x / m)
      (((Finset.range N).filter fun x => x % m = r.val) : Set ℕ) := by
    intro x hx y hy hxy
    simp only [Finset.mem_coe, Finset.mem_filter] at hx hy
    have h1 := Nat.div_add_mod x m
    have h2 := Nat.div_add_mod y m
    omega
  have hmaps : Set.MapsTo (fun x => x / m)
      (((Finset.range N).filter fun x => x % m = r.val) : Set ℕ)
      ((Finset.range (N / m + 1)) : Set ℕ) := by
    intro x hx
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hx ⊢
    exact Nat.lt_succ_of_le (Nat.div_le_div_right hx.1.le)
  have hle := Finset.card_le_card_of_injOn (fun x => x / m) hmaps hinj
  simpa only [Finset.card_range] using hle

private theorem card_resMod_le (m : ℕ) (hm : 0 < m) (r : Fin m) :
    (Finset.univ.filter fun a : BitVec 256 => resMod m hm a = r).card ≤
      2 ^ 136 * (2 ^ 120 / m + 1) := by
  let S := Finset.range (2 ^ 136) ×ˢ ((Finset.range (2 ^ 120)).filter fun x => x % m = r.val)
  have hinj : Set.InjOn (fun a : BitVec 256 => (a.toNat / 2 ^ 120, a.toNat % 2 ^ 120))
      ((Finset.univ.filter fun a : BitVec 256 => resMod m hm a = r) : Set (BitVec 256)) := by
    intro a _ b _ h
    obtain ⟨hq, hr⟩ := Prod.mk.inj h
    apply BitVec.eq_of_toNat_eq
    have ha := Nat.div_add_mod a.toNat (2 ^ 120)
    have hb := Nat.div_add_mod b.toNat (2 ^ 120)
    omega
  have hmaps : Set.MapsTo (fun a : BitVec 256 => (a.toNat / 2 ^ 120, a.toNat % 2 ^ 120))
      ((Finset.univ.filter fun a : BitVec 256 => resMod m hm a = r) : Set (BitVec 256))
      (S : Set (ℕ × ℕ)) := by
    intro a ha
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_product, Finset.mem_range, S] at ha ⊢
    refine ⟨(Nat.div_lt_iff_lt_mul (by decide)).mpr a.isLt, Nat.mod_lt _ (by decide), ?_⟩
    exact congrArg Fin.val ha
  have hle := Finset.card_le_card_of_injOn _ hmaps hinj
  have hS : S.card ≤ 2 ^ 136 * (2 ^ 120 / m + 1) := by
    rw [Finset.card_product, Finset.card_range]
    exact Nat.mul_le_mul_left _ (card_mod_le (2 ^ 120) m hm r)
  exact hle.trans hS

/-- Single-coordinate residue-density bound for `1 ≤ m ≤ 512`. -/
theorem expect_resMod_le {m : ℕ} (hm1 : 1 ≤ m) (hm512 : m ≤ 512)
    (h : Fin m → ℝ) (hh : ∀ r, 0 ≤ h r) :
    (𝔼 a : BitVec 256, h (resMod m hm1 a)) ≤
      (1 + (1 : ℝ) / 2 ^ 110) * (𝔼 r : Fin m, h r) := by
  have hm0 : 0 < m := hm1
  have hdecomp :
      (𝔼 a : BitVec 256, h (resMod m hm0 a)) =
      ∑ r : Fin m,
        (((Finset.univ.filter fun a : BitVec 256 => resMod m hm0 a = r).card : ℝ) / 2 ^ 256) *
          h r := by
    rw [Finset.expect_eq_sum_div_card]
    have hcard : (Fintype.card (BitVec 256) : ℝ) = 2 ^ 256 := by simp
    rw [Finset.card_univ, hcard, Finset.sum_div]
    rw [← Finset.sum_fiberwise_of_maps_to (g := resMod m hm0) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hcongr : ∑ a ∈ Finset.univ.filter (fun a => resMod m hm0 a = r), h (resMod m hm0 a) / 2 ^ 256 =
        ∑ _a ∈ Finset.univ.filter (fun a => resMod m hm0 a = r), h r / 2 ^ 256 := by
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [(Finset.mem_filter.mp ha).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    ring
  have hpt : ∀ r : Fin m,
      (((Finset.univ.filter fun a : BitVec 256 => resMod m hm0 a = r).card : ℝ) / 2 ^ 256) ≤
        (1 + (1 : ℝ) / 2 ^ 110) / (m : ℝ) := by
    intro r
    have hcard : ((Finset.univ.filter fun a : BitVec 256 => resMod m hm0 a = r).card : ℝ) ≤
        ((2 ^ 136 * (2 ^ 120 / m + 1) : ℕ) : ℝ) := by
      exact_mod_cast card_resMod_le m hm0 r
    have hdiv : ((2 ^ 120 / m : ℕ) : ℝ) ≤ (2 ^ 120 : ℝ) / (m : ℝ) := by
      rw [le_div_iff₀ (Nat.cast_pos.mpr hm0)]
      exact_mod_cast Nat.div_mul_le_self (2 ^ 120) m
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm0
    have hm_le : (m : ℝ) ≤ 512 := by exact_mod_cast hm512
    calc
      (((Finset.univ.filter fun a : BitVec 256 => resMod m hm0 a = r).card : ℝ) / 2 ^ 256)
          ≤ ((2 ^ 136 * (2 ^ 120 / m + 1) : ℕ) : ℝ) / 2 ^ 256 := by gcongr
      _ = (((2 ^ 120 / m : ℕ) : ℝ) + 1) / 2 ^ 120 := by push_cast; ring
      _ ≤ ((2 ^ 120 : ℝ) / (m : ℝ) + 1) / 2 ^ 120 := by gcongr
      _ = (1 + (m : ℝ) / 2 ^ 120) / (m : ℝ) := by field_simp
      _ ≤ (1 + (1 : ℝ) / 2 ^ 110) / (m : ℝ) := by
        gcongr
        calc
          (m : ℝ) / 2 ^ 120 ≤ 512 / 2 ^ 120 := by gcongr
          _ ≤ 1 / 2 ^ 110 := by norm_num
  rw [hdecomp, Finset.expect_eq_sum_div_card, Finset.card_univ, Fintype.card_fin,
      Finset.mul_sum]
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun r _ => ?_
  calc
    (((Finset.univ.filter fun a : BitVec 256 => resMod m hm0 a = r).card : ℝ) / 2 ^ 256) * h r
        ≤ ((1 + (1 : ℝ) / 2 ^ 110) / (m : ℝ)) * h r :=
      mul_le_mul_of_nonneg_right (hpt r) (hh r)
    _ = (1 + (1 : ℝ) / 2 ^ 110) * (h r / (m : ℝ)) := by ring

private def finSuccEquiv {α : Type} (G : ℕ) :
    (Fin (G + 1) → α) ≃ α × (Fin G → α) where
  toFun f := (f 0, fun i => f i.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv f := by
    funext i
    refine Fin.cases ?_ ?_ i <;> simp
  right_inv p := by
    rcases p with ⟨a, g⟩
    ext <;> simp

private def piFinSuccEquiv {G : ℕ} (m : Fin (G + 1) → ℕ) :
    (∀ g : Fin (G + 1), Fin (m g)) ≃ Fin (m 0) × (∀ g : Fin G, Fin (m g.succ)) where
  toFun f := (f 0, fun i => f i.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv f := by
    funext i
    refine Fin.cases ?_ ?_ i <;> simp
  right_inv p := by
    rcases p with ⟨a, g⟩
    ext <;> simp

/-- Coordinatewise product residue-density bound for `G` coordinates. -/
theorem expect_residue_density_prod :
    ∀ (G : ℕ) (m : Fin G → ℕ) (hm1 : ∀ g, 1 ≤ m g) (hm512 : ∀ g, m g ≤ 512)
      (F : (∀ g : Fin G, Fin (m g)) → ℝ), (∀ ρ, 0 ≤ F ρ) →
    (𝔼 ω : Fin G → BitVec 256, F (fun g => resMod (m g) (hm1 g) (ω g))) ≤
      (1 + (1 : ℝ) / 2 ^ 110) ^ G * (𝔼 ρ : ∀ g : Fin G, Fin (m g), F ρ)
  | 0, m, _, _, F, _ => by
    simp only [pow_zero, one_mul]
    have h1 : ∀ ω : Fin 0 → BitVec 256,
        F (fun g => resMod (m g) (by exact g.elim0) (ω g)) = F (fun g => g.elim0) := fun ω => by
      congr 1; funext g; exact g.elim0
    have h2 : ∀ ρ : ∀ g : Fin 0, Fin (m g), F ρ = F (fun g => g.elim0) := fun ρ => by
      congr 1; funext g; exact g.elim0
    rw [Finset.expect_congr rfl fun ω _ => h1 ω,
        Finset.expect_congr rfl fun ρ _ => h2 ρ,
        Fintype.expect_const, Fintype.expect_const]
  | G + 1, m, hm1, hm512, F, hF0 => by
    rw [← ex_equiv (finSuccEquiv G).symm, ex_prod]
    rw [← ex_equiv (piFinSuccEquiv m).symm, ex_prod]
    have hstep1 :
        (𝔼 a : BitVec 256, 𝔼 tail : Fin G → BitVec 256,
          F (fun g => resMod (m g) (hm1 g) ((finSuccEquiv G).symm (a, tail) g))) ≤
        (𝔼 a : BitVec 256,
          (1 + (1 : ℝ) / 2 ^ 110) ^ G *
            (𝔼 ρ_tail : ∀ g : Fin G, Fin (m g.succ),
              F ((piFinSuccEquiv m).symm (resMod (m 0) (hm1 0) a, ρ_tail)))) := by
      refine Finset.expect_le_expect fun a _ => ?_
      have harg : ∀ tail : Fin G → BitVec 256,
          (fun g : Fin (G + 1) => resMod (m g) (hm1 g) ((finSuccEquiv G).symm (a, tail) g)) =
          (piFinSuccEquiv m).symm
            (resMod (m 0) (hm1 0) a, fun g : Fin G => resMod (m g.succ) (hm1 g.succ) (tail g)) := by
        intro tail; funext g
        refine Fin.cases ?_ ?_ g <;> simp [finSuccEquiv, piFinSuccEquiv]
      rw [Finset.expect_congr rfl fun tail _ => by rw [harg tail]]
      exact expect_residue_density_prod G (fun g => m g.succ)
        (fun g => hm1 g.succ) (fun g => hm512 g.succ)
        (fun ρ_tail => F ((piFinSuccEquiv m).symm (resMod (m 0) (hm1 0) a, ρ_tail)))
        (fun ρ_tail => hF0 _)
    have hstep2 :
        (𝔼 a : BitVec 256,
          (1 + (1 : ℝ) / 2 ^ 110) ^ G *
            (𝔼 ρ_tail : ∀ g : Fin G, Fin (m g.succ),
              F ((piFinSuccEquiv m).symm (resMod (m 0) (hm1 0) a, ρ_tail)))) ≤
        (1 + (1 : ℝ) / 2 ^ 110) ^ (G + 1) *
          (𝔼 r : Fin (m 0), 𝔼 ρ_tail : ∀ g : Fin G, Fin (m g.succ),
            F ((piFinSuccEquiv m).symm (r, ρ_tail))) := by
      rw [← Finset.mul_expect, pow_succ', mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact expect_resMod_le (hm1 0) (hm512 0)
        (fun r => 𝔼 ρ_tail : ∀ g : Fin G, Fin (m g.succ),
          F ((piFinSuccEquiv m).symm (r, ρ_tail)))
        (fun r => Finset.expect_nonneg fun _ _ => hF0 _)
    exact hstep1.trans hstep2

/-- **Lemma 2.6 (`expect_residue_density_le`)**: for `G ≤ 1023 * 21976` and moduli `1 ≤ m g ≤ 512`,
the pushforward expectation along `resMod` is bounded by `htResidueDensity` times the uniform
residue expectation. -/
theorem expect_residue_density_le {G : ℕ} (hG : G ≤ 1023 * 21976)
    (m : Fin G → ℕ) (hm1 : ∀ g, 1 ≤ m g) (hm512 : ∀ g, m g ≤ 512)
    (F : (∀ g : Fin G, Fin (m g)) → ℝ) (hF0 : ∀ ρ, 0 ≤ F ρ) :
    (𝔼 ω : Fin G → BitVec 256, F (fun g => resMod (m g) (hm1 g) (ω g))) ≤
      htResidueDensity * (𝔼 ρ : ∀ g : Fin G, Fin (m g), F ρ) := by
  refine (expect_residue_density_prod G m hm1 hm512 F hF0).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (Finset.expect_nonneg fun _ _ => hF0 _)
  unfold htResidueDensity
  exact pow_le_pow_right₀ (by norm_num) hG

/-! ## 2. Tree answer/residue spaces, `WShape`, and `Salt.Levels` induction -/

/-- Finite site index type for all child-input words in a tree `sh : Uniform2752.Trees.Shape`. -/
def TreeSite : Shape → Type
  | .leaf _ => Empty
  | .join _ C _ a b => (Fin C ⊕ Fin C) ⊕ TreeSite a ⊕ TreeSite b

instance instFintypeTreeSite : ∀ sh : Shape, Fintype (TreeSite sh)
  | .leaf _ => inferInstanceAs (Fintype Empty)
  | .join _ C _ a b => by
    haveI := instFintypeTreeSite a
    haveI := instFintypeTreeSite b
    exact inferInstanceAs (Fintype ((Fin C ⊕ Fin C) ⊕ TreeSite a ⊕ TreeSite b))

instance instDecidableEqTreeSite : ∀ sh : Shape, DecidableEq (TreeSite sh)
  | .leaf _ => inferInstanceAs (DecidableEq Empty)
  | .join _ C _ a b => by
    haveI := instDecidableEqTreeSite a
    haveI := instDecidableEqTreeSite b
    exact inferInstanceAs (DecidableEq ((Fin C ⊕ Fin C) ⊕ TreeSite a ⊕ TreeSite b))

/-- Structured tree of 256-bit answer tapes matching `sh : Shape`. -/
def AnsTree : Shape → Type
  | .leaf _ => Unit
  | .join _ C _ a b => Tape C (BitVec 256) × AnsTree a × AnsTree b

instance instFintypeAnsTree : ∀ sh : Shape, Fintype (AnsTree sh)
  | .leaf _ => inferInstanceAs (Fintype Unit)
  | .join _ C _ a b => by
    haveI := instFintypeAnsTree a
    haveI := instFintypeAnsTree b
    exact inferInstanceAs (Fintype (Tape C (BitVec 256) × AnsTree a × AnsTree b))

/-- Structured tree of residue tapes matching `sh : Shape`. -/
def ResTree : Shape → Type
  | .leaf _ => Unit
  | .join m C _ a b => Tape C (Fin (max 1 m)) × ResTree a × ResTree b

instance instFintypeResTree : ∀ sh : Shape, Fintype (ResTree sh)
  | .leaf _ => inferInstanceAs (Fintype Unit)
  | .join m C _ a b => by
    haveI := instFintypeResTree a
    haveI := instFintypeResTree b
    exact inferInstanceAs (Fintype (Tape C (Fin (max 1 m)) × ResTree a × ResTree b))

instance instNonemptyResTree : ∀ sh : Shape, Nonempty (ResTree sh)
  | .leaf _ => ⟨()⟩
  | .join m C _ a b => by
    haveI := instNonemptyResTree a
    haveI := instNonemptyResTree b
    haveI : Nonempty (Fin (max 1 m)) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left 1 m)⟩⟩
    exact ⟨(fun _ => Classical.arbitrary _, Classical.arbitrary _, Classical.arbitrary _)⟩

/-- Equivalence between flat site arrays `TreeSite sh → BitVec 256` and structured `AnsTree sh`. -/
def ansTreeEquiv : ∀ sh : Shape, (TreeSite sh → BitVec 256) ≃ AnsTree sh
  | .leaf _ =>
    { toFun := fun _ => ()
      invFun := fun _ e => e.elim
      left_inv := fun f => by funext e; exact e.elim
      right_inv := fun u => by cases u; rfl }
  | .join _ C _ a b =>
    let eA := ansTreeEquiv a
    let eB := ansTreeEquiv b
    { toFun := fun f =>
        (fun x => f (Sum.inl x),
         eA (fun x => f (Sum.inr (Sum.inl x))),
         eB (fun x => f (Sum.inr (Sum.inr x))))
      invFun := fun p => Sum.elim p.1 (Sum.elim (eA.symm p.2.1) (eB.symm p.2.2))
      left_inv := fun f => by
        funext x
        rcases x with x | x | x <;> simp [eA.symm_apply_apply, eB.symm_apply_apply]
      right_inv := fun p => by
        rcases p with ⟨h, tA, tB⟩
        simp [eA.apply_symm_apply, eB.apply_symm_apply] }

/-- Coordinatewise projection `AnsTree sh → ResTree sh` via `resMod (max 1 m)`. -/
def resTreeOf : ∀ sh : Shape, AnsTree sh → ResTree sh
  | .leaf _, _ => ()
  | .join m _ _ a b, (h, tA, tB) =>
    (fun x => resMod (max 1 m) (Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left 1 m)) (h x),
     resTreeOf a tA, resTreeOf b tB)

/-- Total number of residue coordinates in `sh : Shape`. -/
def resCoords : Shape → ℕ
  | .leaf _ => 0
  | .join _ C _ a b => 2 * C + resCoords a + resCoords b

/-- All moduli in `sh` are between `1` and `512`. -/
def modsBounded : Shape → Bool
  | .leaf _ => true
  | .join m _ _ a b => decide (1 ≤ m ∧ m ≤ 512) && modsBounded a && modsBounded b

private theorem expect_tape_resMod_le (C m : ℕ) (hm1 : 1 ≤ m) (hm512 : m ≤ 512)
    (F : Tape C (Fin m) → ℝ) (hF0 : ∀ ρ, 0 ≤ F ρ) :
    (𝔼 h : Tape C (BitVec 256), F (fun x => resMod m hm1 (h x))) ≤
      (1 + (1 : ℝ) / 2 ^ 110) ^ (2 * C) * (𝔼 ρ : Tape C (Fin m), F ρ) := by
  let e : (Fin C ⊕ Fin C) ≃ Fin (2 * C) :=
    (finSumFinEquiv).trans (finCongr (by omega))
  let eA : Tape C (BitVec 256) ≃ (Fin (2 * C) → BitVec 256) :=
    Equiv.arrowCongr e (Equiv.refl _)
  let eR : Tape C (Fin m) ≃ (Fin (2 * C) → Fin m) :=
    Equiv.arrowCongr e (Equiv.refl _)
  rw [← ex_equiv eA.symm, ← ex_equiv eR.symm]
  have h1 := expect_residue_density_prod (2 * C) (fun _ => m) (fun _ => hm1) (fun _ => hm512)
    (fun ρ => F (eR.symm ρ)) (fun ρ => hF0 _)
  refine le_trans ?_ h1
  refine le_of_eq (Finset.expect_congr rfl fun ω _ => ?_)
  congr 1
  funext x
  simp [eA, eR]

/-- Structural residue-density bound directly on `AnsTree sh → ResTree sh`. -/
theorem expect_resTree_density_pow :
    ∀ (sh : Shape), modsBounded sh = true →
      ∀ (F : ResTree sh → ℝ), (∀ ρ, 0 ≤ F ρ) →
    (𝔼 ω : AnsTree sh, F (resTreeOf sh ω)) ≤
      (1 + (1 : ℝ) / 2 ^ 110) ^ (resCoords sh) * (𝔼 ρ : ResTree sh, F ρ)
  | .leaf _, _, F, _ => by
    simp only [resCoords, pow_zero, one_mul, resTreeOf]
    have h1 : ∀ ρ : Unit, F ρ = F () := fun ρ => by cases ρ; rfl
    rw [Finset.expect_congr rfl fun ρ _ => h1 ρ, Fintype.expect_const, Fintype.expect_const]
  | .join m C _ a b, hmod, F, hF0 => by
    simp only [modsBounded, Bool.and_eq_true, decide_eq_true_eq] at hmod
    obtain ⟨⟨⟨hm1, hm512⟩, hma⟩, hmb⟩ := hmod
    have hmax : max 1 m = m := Nat.max_eq_right hm1
    have hmax1 : 1 ≤ max 1 m := Nat.le_max_left 1 m
    have hmax512 : max 1 m ≤ 512 := hmax ▸ hm512
    change (𝔼 p : Tape C (BitVec 256) × AnsTree a × AnsTree b,
        F (fun x => resMod (max 1 m) hmax1 (p.1 x), resTreeOf a p.2.1, resTreeOf b p.2.2)) ≤ _
    rw [ex_prod, ex_prod]
    have hinner : ∀ h : Tape C (BitVec 256),
        (𝔼 t : AnsTree a × AnsTree b,
          F (fun x => resMod (max 1 m) hmax1 (h x), resTreeOf a t.1, resTreeOf b t.2)) ≤
        (1 + (1 : ℝ) / 2 ^ 110) ^ (resCoords a + resCoords b) *
          (𝔼 r : ResTree a × ResTree b,
            F (fun x => resMod (max 1 m) hmax1 (h x), r.1, r.2)) := by
      intro h
      rw [ex_prod, ex_prod, pow_add, mul_assoc]
      have hB : ∀ tA : AnsTree a,
          (𝔼 tB : AnsTree b,
            F (fun x => resMod (max 1 m) hmax1 (h x), resTreeOf a tA, resTreeOf b tB)) ≤
          (1 + (1 : ℝ) / 2 ^ 110) ^ (resCoords b) *
            (𝔼 rB : ResTree b,
              F (fun x => resMod (max 1 m) hmax1 (h x), resTreeOf a tA, rB)) := fun tA =>
        expect_resTree_density_pow b hmb
          (fun rB => F (fun x => resMod (max 1 m) hmax1 (h x), resTreeOf a tA, rB))
          (fun rB => hF0 _)
      have h1 : (𝔼 tA : AnsTree a, 𝔼 tB : AnsTree b,
            F (fun x => resMod (max 1 m) hmax1 (h x), resTreeOf a tA, resTreeOf b tB)) ≤
          (1 + (1 : ℝ) / 2 ^ 110) ^ (resCoords b) *
            (𝔼 tA : AnsTree a, 𝔼 rB : ResTree b,
              F (fun x => resMod (max 1 m) hmax1 (h x), resTreeOf a tA, rB)) := by
        rw [Finset.mul_expect]
        exact Finset.expect_le_expect fun tA _ => hB tA
      have hA := expect_resTree_density_pow a hma
        (fun rA => 𝔼 rB : ResTree b, F (fun x => resMod (max 1 m) hmax1 (h x), rA, rB))
        (fun rA => Finset.expect_nonneg fun _ _ => hF0 _)
      calc
        _ ≤ (1 + (1 : ℝ) / 2 ^ 110) ^ (resCoords b) *
              ((1 + (1 : ℝ) / 2 ^ 110) ^ (resCoords a) *
                (𝔼 rA : ResTree a, 𝔼 rB : ResTree b,
                  F (fun x => resMod (max 1 m) hmax1 (h x), rA, rB))) :=
          h1.trans (mul_le_mul_of_nonneg_left hA (by positivity))
        _ = _ := by ring
    have h1 :
        (𝔼 h : Tape C (BitVec 256), 𝔼 t : AnsTree a × AnsTree b,
          F (fun x => resMod (max 1 m) hmax1 (h x), resTreeOf a t.1, resTreeOf b t.2)) ≤
        (1 + (1 : ℝ) / 2 ^ 110) ^ (resCoords a + resCoords b) *
          (𝔼 h : Tape C (BitVec 256), 𝔼 r : ResTree a × ResTree b,
            F (fun x => resMod (max 1 m) hmax1 (h x), r.1, r.2)) := by
      rw [Finset.mul_expect]
      exact Finset.expect_le_expect fun h _ => hinner h
    have hhead := expect_tape_resMod_le C (max 1 m) hmax1 hmax512
      (fun ρh => 𝔼 r : ResTree a × ResTree b, F (ρh, r.1, r.2))
      (fun ρh => Finset.expect_nonneg fun _ _ => hF0 _)
    have hfin := h1.trans (mul_le_mul_of_nonneg_left hhead (by positivity))
    simpa only [resCoords, pow_add, mul_assoc, mul_left_comm, mul_comm] using hfin

theorem expect_resTree_density_le {sh : Shape} (hmod : modsBounded sh = true)
    (hcnt : resCoords sh ≤ 1023 * 21976)
    (F : ResTree sh → ℝ) (hF0 : ∀ ρ, 0 ≤ F ρ) :
    (𝔼 ω : AnsTree sh, F (resTreeOf sh ω)) ≤
      htResidueDensity * (𝔼 ρ : ResTree sh, F ρ) := by
  refine (expect_resTree_density_pow sh hmod F hF0).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (Finset.expect_nonneg fun _ _ => hF0 _)
  unfold htResidueDensity
  exact pow_le_pow_right₀ (by norm_num) hcnt

/-- Ideal non-root tree block cost `WShape` recursively on `Uniform2752.Trees.Shape`. -/
def WShape (wt : ℕ) : ∀ sh : Shape, ResTree sh → ℕ → ℕ
  | .leaf _, _, T => (wt - 1) * T
  | .join _ _ _ a b, (ρh, ρL, ρR), T =>
    let s := reach ρh T
    s + WShape wt a ρL ((s + 1) / 2) + WShape wt b ρR (s / 2)

private theorem reach_le_two_mul {R : Type} [Fintype R] [DecidableEq R] [Nonempty R]
    {C : ℕ} (h : Tape C R) (T : ℕ) : reach h T ≤ 2 * C := by
  unfold reach
  have h1 := Uniform2754.Calls.stop_bound (Uniform2752.Salt.same (R := R))
    (Uniform2752.Salt.left h) (Uniform2752.Salt.right h) T
  have hl : (Uniform2752.Salt.left h).length = C := by simp [Uniform2752.Salt.left]
  have hr : (Uniform2752.Salt.right h).length = C := by simp [Uniform2752.Salt.right]
  omega

/-- **Lemma 2.7(1) (`levels_ideal_moment_le`)**: structural induction on `Salt.Levels z wt sh P`
bounding the exponential moment of `WShape wt sh ρ T` by `P T` for all `T ≤ sh.out`. -/
theorem levels_ideal_moment_le {z : ℝ} (hz : 1 ≤ z) {wt : ℕ} :
    ∀ {sh : Shape} {P : ℕ → ℝ}, sh.valid = true → Levels z wt sh P →
      ∀ T ≤ sh.out, (𝔼 ρ : ResTree sh, z ^ WShape wt sh ρ T) ≤ P T := by
  intro sh P hval hlev
  induction hlev with
  | @tip n P hcost =>
    intro T hT
    change (𝔼 _ : Unit, z ^ ((wt - 1) * T)) ≤ P T
    rw [Fintype.expect_const]
    exact hcost T hT
  | @join m C n a b A B P hL hR hcost ihL ihR =>
    intro T hT
    simp only [Shape.valid, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      beq_iff_eq] at hval
    obtain ⟨⟨⟨⟨⟨⟨hm0, ha_out⟩, hb_out⟩, _⟩, _⟩, hva⟩, hvb⟩ := hval
    have hstep_le : (𝔼 ρ : ResTree (.join m C n a b), z ^ WShape wt (.join m C n a b) ρ T) ≤
        step z m C A B T := by
      have hz0 : 0 ≤ z := zero_le_one.trans hz
      obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm0)
      have hmax : max 1 (b' + 1) = b' + 1 := Nat.max_eq_right (Nat.succ_le_succ (Nat.zero_le b'))
      change (𝔼 p : Tape C (Fin (max 1 (b' + 1))) × ResTree a × ResTree b,
        z ^ (reach p.1 T + WShape wt a p.2.1 ((reach p.1 T + 1) / 2) +
          WShape wt b p.2.2 (reach p.1 T / 2))) ≤
        𝔼 h : Tape C (Fin (b' + 1)), G z A B (reach h T)
      rw [ex_prod]
      let eT : Tape C (Fin (max 1 (b' + 1))) ≃ Tape C (Fin (b' + 1)) :=
        Equiv.arrowCongr (Equiv.refl _) (finCongr hmax)
      rw [← ex_equiv eT.symm]
      refine Finset.expect_le_expect fun h _ => ?_
      rw [ex_prod]
      have hbound : reach (eT.symm h) T ≤ 2 * C := reach_le_two_mul _ _
      have hsL : (reach (eT.symm h) T + 1) / 2 ≤ a.out := by omega
      have hsR : reach (eT.symm h) T / 2 ≤ b.out := by omega
      have hsplit : ∀ (rA : ResTree a) (rB : ResTree b),
          z ^ (reach (eT.symm h) T + WShape wt a rA ((reach (eT.symm h) T + 1) / 2) +
            WShape wt b rB (reach (eT.symm h) T / 2)) =
          z ^ reach (eT.symm h) T *
            (z ^ WShape wt a rA ((reach (eT.symm h) T + 1) / 2) *
             z ^ WShape wt b rB (reach (eT.symm h) T / 2)) := fun rA rB => by
        rw [pow_add, pow_add, mul_assoc]
      simp only [hsplit, ← Finset.mul_expect, ← Finset.expect_mul]
      have hL_le := ihL hva ((reach (eT.symm h) T + 1) / 2) hsL
      have hR_le := ihR hvb (reach (eT.symm h) T / 2) hsR
      have hL0 : 0 ≤ 𝔼 rA : ResTree a, z ^ WShape wt a rA ((reach (eT.symm h) T + 1) / 2) :=
        Finset.expect_nonneg fun _ _ => pow_nonneg hz0 _
      have hR0 : 0 ≤ 𝔼 rB : ResTree b, z ^ WShape wt b rB (reach (eT.symm h) T / 2) :=
        Finset.expect_nonneg fun _ _ => pow_nonneg hz0 _
      have hmul : (𝔼 rA : ResTree a, z ^ WShape wt a rA ((reach (eT.symm h) T + 1) / 2)) *
            (𝔼 rB : ResTree b, z ^ WShape wt b rB (reach (eT.symm h) T / 2)) ≤
          A ((reach (eT.symm h) T + 1) / 2) * B (reach (eT.symm h) T / 2) :=
        mul_le_mul hL_le hR_le hR0 (hL0.trans hL_le)
      have hG : z ^ reach (eT.symm h) T *
            ((𝔼 rA : ResTree a, z ^ WShape wt a rA ((reach (eT.symm h) T + 1) / 2)) *
             (𝔼 rB : ResTree b, z ^ WShape wt b rB (reach (eT.symm h) T / 2))) ≤
          G z A B (reach (eT.symm h) T) :=
        mul_le_mul_of_nonneg_left hmul (pow_nonneg hz0 _)
      -- `reach (eT.symm h) T = reach h T` since `max 1 (b' + 1) = b' + 1`
      have hreach_eq' : reach (eT.symm h) T = reach h T := by
        have hcast : ∀ (m₁ m₂ : ℕ) (heq : m₁ = m₂) (h1 : Tape C (Fin m₁)),
            reach h1 T = reach (fun x => finCongr heq (h1 x)) T := by
          rintro m₁ _ rfl h1
          rfl
        have := hcast (max 1 (b' + 1)) (b' + 1) hmax (eT.symm h)
        simpa [eT] using this
      rw [hreach_eq'] at hG
      exact hG
    exact hstep_le.trans (hcost T hT)

/-- **Lemma 2.7(2) (`levels_root_step_le`)**: at a root join `.join (b + 1) C n l r` whose
children satisfy `Salt.Levels z wt l A` and `Salt.Levels z wt r B`, the exponential moment of
`WShape` is bounded by `Salt.step z (b + 1) C A B t` for EVERY `t : ℕ` (no `t ≤ n` needed). -/
theorem levels_root_step_le {z : ℝ} (hz : 1 ≤ z) {wt b C n : ℕ}
    {l r : Shape} {A B : ℕ → ℝ}
    (hvl : l.valid = true) (hvr : r.valid = true)
    (hl_out : l.out = C) (hr_out : r.out = C)
    (hL : Levels z wt l A) (hR : Levels z wt r B) (t : ℕ) :
    (𝔼 ρ : ResTree (.join (b + 1) C n l r),
      z ^ WShape wt (.join (b + 1) C n l r) ρ t) ≤
    step z (b + 1) C A B t := by
  have hz0 : 0 ≤ z := zero_le_one.trans hz
  have hmax : max 1 (b + 1) = b + 1 := Nat.max_eq_right (Nat.succ_le_succ (Nat.zero_le b))
  change (𝔼 p : Tape C (Fin (max 1 (b + 1))) × ResTree l × ResTree r,
    z ^ (reach p.1 t + WShape wt l p.2.1 ((reach p.1 t + 1) / 2) +
      WShape wt r p.2.2 (reach p.1 t / 2))) ≤
    𝔼 h : Tape C (Fin (b + 1)), G z A B (reach h t)
  rw [ex_prod]
  let eT : Tape C (Fin (max 1 (b + 1))) ≃ Tape C (Fin (b + 1)) :=
    Equiv.arrowCongr (Equiv.refl _) (finCongr hmax)
  rw [← ex_equiv eT.symm]
  refine Finset.expect_le_expect fun h _ => ?_
  rw [ex_prod]
  have hbound : reach (eT.symm h) t ≤ 2 * C := reach_le_two_mul _ _
  have hsL : (reach (eT.symm h) t + 1) / 2 ≤ l.out := by omega
  have hsR : reach (eT.symm h) t / 2 ≤ r.out := by omega
  have hsplit : ∀ (rA : ResTree l) (rB : ResTree r),
      z ^ (reach (eT.symm h) t + WShape wt l rA ((reach (eT.symm h) t + 1) / 2) +
        WShape wt r rB (reach (eT.symm h) t / 2)) =
      z ^ reach (eT.symm h) t *
        (z ^ WShape wt l rA ((reach (eT.symm h) t + 1) / 2) *
         z ^ WShape wt r rB (reach (eT.symm h) t / 2)) := fun rA rB => by
    rw [pow_add, pow_add, mul_assoc]
  simp only [hsplit, ← Finset.mul_expect, ← Finset.expect_mul]
  have hL_le := levels_ideal_moment_le hz hvl hL ((reach (eT.symm h) t + 1) / 2) hsL
  have hR_le := levels_ideal_moment_le hz hvr hR (reach (eT.symm h) t / 2) hsR
  have hL0 : 0 ≤ 𝔼 rA : ResTree l, z ^ WShape wt l rA ((reach (eT.symm h) t + 1) / 2) :=
    Finset.expect_nonneg fun _ _ => pow_nonneg hz0 _
  have hR0 : 0 ≤ 𝔼 rB : ResTree r, z ^ WShape wt r rB (reach (eT.symm h) t / 2) :=
    Finset.expect_nonneg fun _ _ => pow_nonneg hz0 _
  have hmul := mul_le_mul hL_le hR_le hR0 (hL0.trans hL_le)
  have hG : z ^ reach (eT.symm h) t *
        ((𝔼 rA : ResTree l, z ^ WShape wt l rA ((reach (eT.symm h) t + 1) / 2)) *
         (𝔼 rB : ResTree r, z ^ WShape wt r rB (reach (eT.symm h) t / 2))) ≤
      G z A B (reach (eT.symm h) t) :=
    mul_le_mul_of_nonneg_left hmul (pow_nonneg hz0 _)
  have hreach_eq' : reach (eT.symm h) t = reach h t := by
    have hcast : ∀ (m₁ m₂ : ℕ) (heq : m₁ = m₂) (h1 : Tape C (Fin m₁)),
        reach h1 t = reach (fun x => finCongr heq (h1 x)) t := by
      rintro m₁ _ rfl h1; rfl
    simpa [eT] using hcast (max 1 (b + 1)) (b + 1) hmax (eT.symm h)
  rw [hreach_eq'] at hG
  exact hG

/-! ## 3. Screened offer mean and HT0/HT1/HT2 stage-coupling theorems -/

/-- Exact screened offer acceptance probability at any legal carry `c < newCT l` (`l < 4`). -/
theorem screened_accept_mean {l c : ℕ} (hl : l < 4) (hc : c < newCT l) :
    (𝔼 a : BitVec 256,
      if accept l c (fun d => decide ((layer l).Screened d)) a then (1 : ℝ) else 0) =
    ((hits * (data l).screened : ℕ) : ℝ) / Tt := by
  rw [Finset.expect_eq_sum_div_card, Finset.card_univ]
  have hsum : (∑ a : BitVec 256,
      if accept l c (fun d => decide ((layer l).Screened d)) a then (1 : ℝ) else 0) =
      ((Finset.univ.filter fun a =>
        accept l c (fun d => decide ((layer l).Screened d)) a).card : ℝ) := by
    simp [Finset.sum_boole]
  rw [hsum, screened_card hl hc]
  have hcard : (Fintype.card (BitVec 256) : ℝ) = 2 ^ 256 := by simp
  rw [hcard]
  unfold Tt
  push_cast
  ring

theorem ht0_screened_B : hits * (data 1).screened = Low2752T0.J.B := by decide
theorem ht1_screened_B : hits * (data 2).screened = Low2752T1.J.B := by decide
theorem ht2_screened_B : hits * (data 3).screened = Low2752T2.J.B := by decide

theorem ht0_modsBounded : modsBounded Uniform2752.Trees.ht0 = true := by decide
theorem ht1_modsBounded : modsBounded Uniform2752.Trees.ht1 = true := by decide
theorem ht2_modsBounded : modsBounded Uniform2752.Trees.ht2 = true := by decide

theorem ht0_resCoords_le : resCoords Uniform2752.Trees.ht0 ≤ 1023 * 21976 := by decide
theorem ht1_resCoords_le : resCoords Uniform2752.Trees.ht1 ≤ 1023 * 21976 := by decide
theorem ht2_resCoords_le : resCoords Uniform2752.Trees.ht2 ≤ 1023 * 21976 := by decide

/-- Uniform arrays on the priced summand keep their law after forgetting scratch coordinates. -/
theorem expect_priced_sum_marginal {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (f : (I → BitVec 256) → ℝ) :
    (𝔼 ω : I ⊕ J → BitVec 256, f (fun i => ω (Sum.inl i))) = 𝔼 ω : I → BitVec 256, f ω := by
  let e : (I ⊕ J → BitVec 256) ≃ (I → BitVec 256) × (J → BitVec 256) :=
    { toFun := fun ω => (fun i => ω (Sum.inl i),fun j => ω (Sum.inr j))
      invFun := fun p => Sum.elim p.1 p.2
      left_inv := by intro ω; funext k; cases k <;> rfl
      right_inv := by rintro ⟨a,b⟩; rfl }
  exact (ex_equiv e (fun p => f p.1)).trans (ex_fst f)

/-- The exchange may carry auxiliary answers. The ideal cost uses its uniform priced marginal. -/
theorem ht_cylinder_couple_projected_le {D : Finset Query} {I : Type}
    [Fintype I] [DecidableEq I]
    (S_pre : Finset D) (v_pre : S_pre → BitVec 256)
    (succ Good : (D → BitVec 256) → Prop) (cost : (D → BitVec 256) → ℕ)
    {l c setup wt b C O : ℕ} {shL shR : Shape} {A B : List ℕ}
    (hl : l < 4) (hc : c < newCT l)
    (hvl : shL.valid = true) (hvr : shR.valid = true)
    (hl_out : shL.out = C) (hr_out : shR.out = C)
    (hmod : modsBounded (.join (b + 1) C O shL shR) = true)
    (hcnt : resCoords (.join (b + 1) C O shL shR) ≤ 1023 * 21976)
    (hL : Levels (blockRate BUDGET_SIGN) wt shL (ordinate A))
    (hR : Levels (blockRate BUDGET_SIGN) wt shR (ordinate B))
    (T_steps : ℕ)
    (stepReq : ℕ → List (BitVec 256) →
      Option (Unread S_pre × I))
    (project : (I → BitVec 256) → ((TreeSite (.join (b + 1) C O shL shR) ⊕ Fin O) → BitVec 256))
    (uniform : ∀ f : ((TreeSite (.join (b + 1) C O shL shR) ⊕ Fin O) → BitVec 256) → ℝ,
      (𝔼 ω : I → BitVec 256, f (project ω)) =
        𝔼 ω : TreeSite (.join (b + 1) C O shL shR) ⊕ Fin O → BitVec 256, f ω)
    (hcost : ∀ z₀ ω₀,
      let g := mergeCyl S_pre v_pre z₀
      let ω := project (ordinalCouple stepReq T_steps (z₀, ω₀)).2
      let ω_tree := ansTreeEquiv (.join (b + 1) C O shL shR) (fun x => ω (Sum.inl x))
      let ω_off := fun k : Fin O => ω (Sum.inr k)
      let acc := accept l c (fun d => decide ((layer l).Screened d))
      let t_star := tries acc ω_off (List.finRange O)
      succ g → Good g →
      cost g ≤ setup + t_star +
        WShape wt (.join (b + 1) C O shL shR)
          (resTreeOf (.join (b + 1) C O shL shR) ω_tree) t_star) :
    let R := blockRate BUDGET_SIGN
    (𝔼 g : D → BitVec 256, if Cyl S_pre v_pre g ∧ succ g ∧ Good g then R ^ cost g else 0) ≤
    (htResidueDensity * (R ^ setup *
      geo (((hits * (data l).screened : ℕ) : ℝ) / Tt) O (fun t => R ^ t *
        step R (b + 1) C (ordinate A) (ordinate B) t))) *
      (𝔼 g : D → BitVec 256, if Cyl S_pre v_pre g then (1 : ℝ) else 0) := by
  let sh := Shape.join (b + 1) C O shL shR
  let R := blockRate BUDGET_SIGN
  have hR1 : 1 ≤ R := blockRate_one _
  have hR0 : 0 ≤ R := zero_le_one.trans hR1
  let acc := accept l c (fun d => decide ((layer l).Screened d))
  have hrew :
      (𝔼 g : D → BitVec 256, if Cyl S_pre v_pre g ∧ succ g ∧ Good g then R ^ cost g else 0) =
      (𝔼 g : D → BitVec 256,
        if Cyl S_pre v_pre g then (if succ g ∧ Good g then R ^ cost g else 0) else 0) :=
    Finset.expect_congr rfl fun g _ => by by_cases h1 : Cyl S_pre v_pre g <;> simp [h1]
  rw [hrew, expect_cyl_factor S_pre v_pre]
  refine mul_le_mul_of_nonneg_right ?_
    (Finset.expect_nonneg fun _ _ => by split_ifs <;> norm_num)
  let Ψ : (TreeSite sh ⊕ Fin O → BitVec 256) → ℝ := fun ω =>
    let ω_tree := ansTreeEquiv sh (fun x => ω (Sum.inl x))
    let ω_off := fun k : Fin O => ω (Sum.inr k)
    let t_star := tries acc ω_off (List.finRange O)
    R ^ (setup + t_star + WShape wt sh (resTreeOf sh ω_tree) t_star)
  have hcouple :
      (𝔼 z : Unread S_pre → BitVec 256,
        if succ (mergeCyl S_pre v_pre z) ∧ Good (mergeCyl S_pre v_pre z) then
          R ^ cost (mergeCyl S_pre v_pre z) else 0) ≤
      𝔼 ω : TreeSite sh ⊕ Fin O → BitVec 256, Ψ ω := by
    rw [← uniform Ψ]
    refine expect_ordinal_coupled_le stepReq T_steps _ (fun ω => Ψ (project ω)) fun z₀ ω₀ => ?_
    by_cases hsg : succ (mergeCyl S_pre v_pre z₀) ∧ Good (mergeCyl S_pre v_pre z₀)
    · rw [if_pos hsg]
      exact pow_le_pow_right₀ hR1 (hcost z₀ ω₀ hsg.1 hsg.2)
    · rw [if_neg hsg]
      exact pow_nonneg hR0 _
  let eSum : (TreeSite sh ⊕ Fin O → BitVec 256) ≃ AnsTree sh × (Fin O → BitVec 256) :=
    { toFun := fun ω => (ansTreeEquiv sh (fun x => ω (Sum.inl x)), fun k => ω (Sum.inr k))
      invFun := fun p => Sum.elim ((ansTreeEquiv sh).symm p.1) p.2
      left_inv := fun ω => by
        funext x
        rcases x with x | k
        · simp
        · rfl
      right_inv := fun p => by
        rcases p with ⟨t, o⟩
        simp }
  have hprod :
      (𝔼 ω : TreeSite sh ⊕ Fin O → BitVec 256, Ψ ω) =
      R ^ setup *
        (𝔼 ω_tree : AnsTree sh,
          𝔼 ω_off : Fin O → BitVec 256,
            R ^ tries acc ω_off (List.finRange O) *
              R ^ WShape wt sh (resTreeOf sh ω_tree) (tries acc ω_off (List.finRange O))) := by
    rw [← ex_equiv eSum.symm, ex_prod, Finset.mul_expect]
    refine Finset.expect_congr rfl fun ω_tree _ => ?_
    rw [Finset.mul_expect]
    refine Finset.expect_congr rfl fun ω_off _ => ?_
    simp only [Ψ, eSum, Equiv.coe_fn_symm_mk, Sum.elim_inl, Sum.elim_inr,
      Equiv.apply_symm_apply]
    rw [pow_add, pow_add, mul_assoc]
  have hx := screened_accept_mean hl hc
  have hx0 : 0 ≤ ((hits * (data l).screened : ℕ) : ℝ) / Tt := by positivity
  have hx1 : ((hits * (data l).screened : ℕ) : ℝ) / Tt ≤ 1 := by
    rw [← hx]
    have h1 : (𝔼 a : BitVec 256,
        if acc a then (1 : ℝ) else 0) ≤ 𝔼 _a : BitVec 256, (1 : ℝ) :=
      Finset.expect_le_expect fun _ _ => by split_ifs <;> norm_num
    simpa [Fintype.expect_const] using h1
  have htries :
      (𝔼 ω_tree : AnsTree sh,
        𝔼 ω_off : Fin O → BitVec 256,
          R ^ tries acc ω_off (List.finRange O) *
            R ^ WShape wt sh (resTreeOf sh ω_tree) (tries acc ω_off (List.finRange O))) =
      geo (((hits * (data l).screened : ℕ) : ℝ) / Tt) O (fun t =>
        R ^ t * (𝔼 ω_tree : AnsTree sh, R ^ WShape wt sh (resTreeOf sh ω_tree) t)) := by
    have hinner : ∀ ω_tree : AnsTree sh,
        (𝔼 ω_off : Fin O → BitVec 256,
          R ^ tries acc ω_off (List.finRange O) *
            R ^ WShape wt sh (resTreeOf sh ω_tree) (tries acc ω_off (List.finRange O))) =
        geo (((hits * (data l).screened : ℕ) : ℝ) / Tt) O (fun t =>
          R ^ t * R ^ WShape wt sh (resTreeOf sh ω_tree) t) := fun ω_tree => by
      have h := ex_tries acc hx (List.finRange O) (List.nodup_finRange O)
        (fun t => R ^ t * R ^ WShape wt sh (resTreeOf sh ω_tree) t)
      simpa only [List.length_finRange] using h
    rw [Finset.expect_congr rfl fun ω_tree _ => hinner ω_tree, geo_ex]
    congr 1
    funext t
    rw [← Finset.mul_expect]
  have htree_le : ∀ t,
      (𝔼 ω_tree : AnsTree sh, R ^ WShape wt sh (resTreeOf sh ω_tree) t) ≤
      htResidueDensity * step R (b + 1) C (ordinate A) (ordinate B) t := fun t => by
    have h1 := expect_resTree_density_le hmod hcnt
      (fun ρ => R ^ WShape wt sh ρ t) (fun _ => pow_nonneg hR0 _)
    have h2 := levels_root_step_le hR1 hvl hvr hl_out hr_out hL hR t
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (zero_le_one.trans one_le_htResidueDensity))
  have hgeo_le :
      geo (((hits * (data l).screened : ℕ) : ℝ) / Tt) O (fun t =>
        R ^ t * (𝔼 ω_tree : AnsTree sh, R ^ WShape wt sh (resTreeOf sh ω_tree) t)) ≤
      htResidueDensity * geo (((hits * (data l).screened : ℕ) : ℝ) / Tt) O (fun t =>
        R ^ t * step R (b + 1) C (ordinate A) (ordinate B) t) := by
    rw [← geo_smul]
    refine geo_mono hx0 hx1 O fun t _ => ?_
    have := mul_le_mul_of_nonneg_left (htree_le t) (pow_nonneg hR0 t)
    linarith
  calc
    (𝔼 z : Unread S_pre → BitVec 256,
        if succ (mergeCyl S_pre v_pre z) ∧ Good (mergeCyl S_pre v_pre z) then
          R ^ cost (mergeCyl S_pre v_pre z) else 0)
        ≤ R ^ setup * geo (((hits * (data l).screened : ℕ) : ℝ) / Tt) O (fun t =>
            R ^ t * (𝔼 ω_tree : AnsTree sh, R ^ WShape wt sh (resTreeOf sh ω_tree) t)) := by
          rw [← htries, ← hprod]; exact hcouple
    _ ≤ R ^ setup * (htResidueDensity * geo (((hits * (data l).screened : ℕ) : ℝ) / Tt) O (fun t =>
          R ^ t * step R (b + 1) C (ordinate A) (ordinate B) t)) :=
          mul_le_mul_of_nonneg_left hgeo_le (pow_nonneg hR0 setup)
    _ = htResidueDensity * (R ^ setup * geo (((hits * (data l).screened : ℕ) : ℝ) / Tt) O (fun t =>
          R ^ t * step R (b + 1) C (ordinate A) (ordinate B) t)) := by ring

/-- Generic per-cylinder HT coupling theorem (`ht_good_cost_le` + `expect_cyl_factor` +
`expect_ordinal_coupled_le` + `ex_tries` + `expect_resTree_density_le` + `levels_root_step_le`). -/
theorem ht_cylinder_couple_le {D : Finset Query}
    (S_pre : Finset D) (v_pre : S_pre → BitVec 256)
    (succ Good : (D → BitVec 256) → Prop) (cost : (D → BitVec 256) → ℕ)
    {l c setup wt b C O : ℕ} {shL shR : Shape} {A B : List ℕ}
    (hl : l < 4) (hc : c < newCT l)
    (hvl : shL.valid = true) (hvr : shR.valid = true)
    (hl_out : shL.out = C) (hr_out : shR.out = C)
    (hmod : modsBounded (.join (b + 1) C O shL shR) = true)
    (hcnt : resCoords (.join (b + 1) C O shL shR) ≤ 1023 * 21976)
    (hL : Levels (blockRate BUDGET_SIGN) wt shL (ordinate A))
    (hR : Levels (blockRate BUDGET_SIGN) wt shR (ordinate B))
    (T_steps : ℕ)
    (stepReq : ℕ → List (BitVec 256) →
      Option (Unread S_pre × (TreeSite (.join (b + 1) C O shL shR) ⊕ Fin O)))
    (hcost : ∀ z₀ ω₀,
      let g := mergeCyl S_pre v_pre z₀
      let ω := (ordinalCouple stepReq T_steps (z₀, ω₀)).2
      let ω_tree := ansTreeEquiv (.join (b + 1) C O shL shR) (fun x => ω (Sum.inl x))
      let ω_off := fun k : Fin O => ω (Sum.inr k)
      let acc := accept l c (fun d => decide ((layer l).Screened d))
      let t_star := tries acc ω_off (List.finRange O)
      succ g → Good g →
      cost g ≤ setup + t_star +
        WShape wt (.join (b + 1) C O shL shR)
          (resTreeOf (.join (b + 1) C O shL shR) ω_tree) t_star) :
    let R := blockRate BUDGET_SIGN
    (𝔼 g : D → BitVec 256, if Cyl S_pre v_pre g ∧ succ g ∧ Good g then R ^ cost g else 0) ≤
    (htResidueDensity * (R ^ setup *
      geo (((hits * (data l).screened : ℕ) : ℝ) / Tt) O (fun t => R ^ t *
        step R (b + 1) C (ordinate A) (ordinate B) t))) *
      (𝔼 g : D → BitVec 256, if Cyl S_pre v_pre g then (1 : ℝ) else 0) :=
  ht_cylinder_couple_projected_le S_pre v_pre succ Good cost hl hc hvl hvr hl_out hr_out
    hmod hcnt hL hR T_steps stepReq id (fun _ => rfl) hcost

/-- **Theorem 2.8 (`ht0_hcouple_concrete`, `CERT.3.2.6.2`)**: proves `hcouple` for HT0 on any
event `E` partitioned into disjoint post-setup coordinate cylinders `Cyl (S_pre α) (v_pre α)`
each carrying a causal ordinal schedule satisfying `ht_good_cost_le`. -/
theorem ht0_hcouple_concrete {D : Finset Query} {α : Type} [Fintype α]
    (E succ1 Good1 : (D → BitVec 256) → Prop) (cost : (D → BitVec 256) → ℕ)
    (S_pre : α → Finset D) (v_pre : ∀ a : α, S_pre a → BitVec 256)
    (hpart : ∀ g, E g ↔ ∃ a, Cyl (S_pre a) (v_pre a) g)
    (hdisj : ∀ a b g, Cyl (S_pre a) (v_pre a) g → Cyl (S_pre b) (v_pre b) g → a = b)
    (carry : α → ℕ) (hcarry : ∀ a, carry a < newCT 1)
    (T_steps : α → ℕ)
    (stepReq : ∀ a : α, ℕ → List (BitVec 256) →
      Option (Unread (S_pre a) × (TreeSite Uniform2752.Trees.ht0 ⊕ Fin 898520)))
    (hcost : ∀ a z₀ ω₀,
      let g := mergeCyl (S_pre a) (v_pre a) z₀
      let ω := (ordinalCouple (stepReq a) (T_steps a) (z₀, ω₀)).2
      let ω_tree := ansTreeEquiv Uniform2752.Trees.ht0 (fun x => ω (Sum.inl x))
      let ω_off := fun k : Fin 898520 => ω (Sum.inr k)
      let acc := accept 1 (carry a) (fun d => decide ((layer 1).Screened d))
      let t_star := tries acc ω_off (List.finRange 898520)
      succ1 g → Good1 g →
      cost g ≤ 570411 + t_star +
        WShape 1 Uniform2752.Trees.ht0 (resTreeOf Uniform2752.Trees.ht0 ω_tree) t_star) :
    let R := blockRate BUDGET_SIGN
    (𝔼 g : D → BitVec 256, if E g ∧ succ1 g ∧ Good1 g then R ^ cost g else 0) ≤
    (htResidueDensity * (R ^ 570411 *
      geo ((Low2752T0.J.B : ℝ) / Tt) 898520 (fun t => R ^ t *
        step R (Low2752T0.J.b + 1) Low2752T0.J.C
          (ordinate Low2752T0.c8.table) (ordinate Low2752T0.c8.table) t))) *
      (𝔼 g : D → BitVec 256, if E g then (1 : ℝ) else 0) := by
  dsimp only
  have hR1 : 1 ≤ blockRate BUDGET_SIGN := blockRate_one _
  have hzn : blockRate BUDGET_SIGN * S ≤ (Uniform2752.ChildRepair.zn : ℝ) := by
    change Alias29.Signing.rate 3744996 * S ≤ _; exact zS_rate.1
  have htabL := (Low2752T0.childL (blockRate BUDGET_SIGN) hR1 hzn).2
  have htabR := (Low2752T0.childR (blockRate BUDGET_SIGN) hR1 hzn).2
  have hvl : Low2752T0.c8.shape.valid = true := by decide
  have hl_out : Low2752T0.c8.shape.out = 10611 := by decide
  have hLpart : ∀ g, (E g ∧ succ1 g ∧ Good1 g) ↔ ∃ a, Cyl (S_pre a) (v_pre a) g ∧ succ1 g ∧ Good1 g :=
    fun g => by constructor
                · rintro ⟨hE, hs, hg⟩; obtain ⟨a, ha⟩ := (hpart g).mp hE; exact ⟨a, ha, hs, hg⟩
                · rintro ⟨a, ha, hs, hg⟩; exact ⟨(hpart g).mpr ⟨a, ha⟩, hs, hg⟩
  have hLdisj : ∀ a b g, (Cyl (S_pre a) (v_pre a) g ∧ succ1 g ∧ Good1 g) →
      (Cyl (S_pre b) (v_pre b) g ∧ succ1 g ∧ Good1 g) → a = b :=
    fun a b g ha hb => hdisj a b g ha.1 hb.1
  rw [expect_of_disjoint_cyl_partition (fun g => E g ∧ succ1 g ∧ Good1 g)
        (fun a g => Cyl (S_pre a) (v_pre a) g ∧ succ1 g ∧ Good1 g) hLpart hLdisj,
      expect_of_disjoint_cyl_partition E (fun a g => Cyl (S_pre a) (v_pre a) g) hpart hdisj,
      Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  have hcyl := ht_cylinder_couple_le (S_pre a) (v_pre a) succ1 Good1 cost
    (l := 1) (c := carry a) (setup := 570411) (wt := 1)
    (b := Low2752T0.J.b) (C := Low2752T0.J.C) (O := 898520)
    (shL := Low2752T0.c8.shape) (shR := Low2752T0.c8.shape)
    (A := Low2752T0.c8.table) (B := Low2752T0.c8.table)
    (by decide) (hcarry a) hvl hvl hl_out hl_out
    ht0_modsBounded ht0_resCoords_le htabL htabR (T_steps a) (stepReq a) (hcost a)
  rw [ht0_screened_B] at hcyl
  exact hcyl

/-- **Theorem 2.8 (`ht1_hcouple_concrete`, `CERT.3.2.6.3`)**: proves `hcouple` for HT1 on any
event `E` partitioned into disjoint post-setup coordinate cylinders. -/
theorem ht1_hcouple_concrete {D : Finset Query} {α : Type} [Fintype α]
    (E succ2 Good2 : (D → BitVec 256) → Prop) (cost : (D → BitVec 256) → ℕ)
    (S_pre : α → Finset D) (v_pre : ∀ a : α, S_pre a → BitVec 256)
    (hpart : ∀ g, E g ↔ ∃ a, Cyl (S_pre a) (v_pre a) g)
    (hdisj : ∀ a b g, Cyl (S_pre a) (v_pre a) g → Cyl (S_pre b) (v_pre b) g → a = b)
    (carry : α → ℕ) (hcarry : ∀ a, carry a < newCT 2)
    (T_steps : α → ℕ)
    (stepReq : ∀ a : α, ℕ → List (BitVec 256) →
      Option (Unread (S_pre a) × (TreeSite Uniform2752.Trees.ht1 ⊕ Fin 1090041)))
    (hcost : ∀ a z₀ ω₀,
      let g := mergeCyl (S_pre a) (v_pre a) z₀
      let ω := (ordinalCouple (stepReq a) (T_steps a) (z₀, ω₀)).2
      let ω_tree := ansTreeEquiv Uniform2752.Trees.ht1 (fun x => ω (Sum.inl x))
      let ω_off := fun k : Fin 1090041 => ω (Sum.inr k)
      let acc := accept 2 (carry a) (fun d => decide ((layer 2).Screened d))
      let t_star := tries acc ω_off (List.finRange 1090041)
      succ2 g → Good2 g →
      cost g ≤ 917683 + t_star +
        WShape 2 Uniform2752.Trees.ht1 (resTreeOf Uniform2752.Trees.ht1 ω_tree) t_star) :
    let R := blockRate BUDGET_SIGN
    (𝔼 g : D → BitVec 256, if E g ∧ succ2 g ∧ Good2 g then R ^ cost g else 0) ≤
    (htResidueDensity * (R ^ 917683 *
      geo ((Low2752T1.J.B : ℝ) / Tt) 1090041 (fun t => R ^ t *
        step R (Low2752T1.J.b + 1) Low2752T1.J.C
          (ordinate Low2752T1.c9.table) (ordinate Low2752T1.c16.table) t))) *
      (𝔼 g : D → BitVec 256, if E g then (1 : ℝ) else 0) := by
  dsimp only
  have hR1 : 1 ≤ blockRate BUDGET_SIGN := blockRate_one _
  have hzn : blockRate BUDGET_SIGN * S ≤ (Uniform2752.ChildRepair.zn : ℝ) := by
    change Alias29.Signing.rate 3744996 * S ≤ _; exact zS_rate.1
  have htabL := (Low2752T1.childL (blockRate BUDGET_SIGN) hR1 hzn).2
  have htabR := (Low2752T1.childR (blockRate BUDGET_SIGN) hR1 hzn).2
  have hvl : Low2752T1.c9.shape.valid = true := by decide
  have hvr : Low2752T1.c16.shape.valid = true := by decide
  have hl_out : Low2752T1.c9.shape.out = 9270 := by decide
  have hr_out : Low2752T1.c16.shape.out = 9270 := by decide
  have hLpart : ∀ g, (E g ∧ succ2 g ∧ Good2 g) ↔ ∃ a, Cyl (S_pre a) (v_pre a) g ∧ succ2 g ∧ Good2 g :=
    fun g => by constructor
                · rintro ⟨hE, hs, hg⟩; obtain ⟨a, ha⟩ := (hpart g).mp hE; exact ⟨a, ha, hs, hg⟩
                · rintro ⟨a, ha, hs, hg⟩; exact ⟨(hpart g).mpr ⟨a, ha⟩, hs, hg⟩
  have hLdisj : ∀ a b g, (Cyl (S_pre a) (v_pre a) g ∧ succ2 g ∧ Good2 g) →
      (Cyl (S_pre b) (v_pre b) g ∧ succ2 g ∧ Good2 g) → a = b :=
    fun a b g ha hb => hdisj a b g ha.1 hb.1
  rw [expect_of_disjoint_cyl_partition (fun g => E g ∧ succ2 g ∧ Good2 g)
        (fun a g => Cyl (S_pre a) (v_pre a) g ∧ succ2 g ∧ Good2 g) hLpart hLdisj,
      expect_of_disjoint_cyl_partition E (fun a g => Cyl (S_pre a) (v_pre a) g) hpart hdisj,
      Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  have hcyl := ht_cylinder_couple_le (S_pre a) (v_pre a) succ2 Good2 cost
    (l := 2) (c := carry a) (setup := 917683) (wt := 2)
    (b := Low2752T1.J.b) (C := Low2752T1.J.C) (O := 1090041)
    (shL := Low2752T1.c9.shape) (shR := Low2752T1.c16.shape)
    (A := Low2752T1.c9.table) (B := Low2752T1.c16.table)
    (by decide) (hcarry a) hvl hvr hl_out hr_out
    ht1_modsBounded ht1_resCoords_le htabL htabR (T_steps a) (stepReq a) (hcost a)
  rw [ht1_screened_B] at hcyl
  exact hcyl

/-- **Theorem 2.8 (`ht2_hcouple_concrete`, `CERT.3.2.6.4`)**: proves `hcouple` for HT2 on any
event `E` partitioned into disjoint post-setup coordinate cylinders. -/
theorem ht2_hcouple_concrete {D : Finset Query} {α : Type} [Fintype α]
    (E succ3 Good3 : (D → BitVec 256) → Prop) (cost : (D → BitVec 256) → ℕ)
    (S_pre : α → Finset D) (v_pre : ∀ a : α, S_pre a → BitVec 256)
    (hpart : ∀ g, E g ↔ ∃ a, Cyl (S_pre a) (v_pre a) g)
    (hdisj : ∀ a b g, Cyl (S_pre a) (v_pre a) g → Cyl (S_pre b) (v_pre b) g → a = b)
    (carry : α → ℕ) (hcarry : ∀ a, carry a < newCT 3)
    (T_steps : α → ℕ)
    (stepReq : ∀ a : α, ℕ → List (BitVec 256) →
      Option (Unread (S_pre a) × (TreeSite Uniform2752.Trees.ht2 ⊕ Fin 1328199)))
    (hcost : ∀ a z₀ ω₀,
      let g := mergeCyl (S_pre a) (v_pre a) z₀
      let ω := (ordinalCouple (stepReq a) (T_steps a) (z₀, ω₀)).2
      let ω_tree := ansTreeEquiv Uniform2752.Trees.ht2 (fun x => ω (Sum.inl x))
      let ω_off := fun k : Fin 1328199 => ω (Sum.inr k)
      let acc := accept 3 (carry a) (fun d => decide ((layer 3).Screened d))
      let t_star := tries acc ω_off (List.finRange 1328199)
      succ3 g → Good3 g →
      cost g ≤ 570411 + t_star +
        WShape 2 Uniform2752.Trees.ht2 (resTreeOf Uniform2752.Trees.ht2 ω_tree) t_star) :
    let R := blockRate BUDGET_SIGN
    (𝔼 g : D → BitVec 256, if E g ∧ succ3 g ∧ Good3 g then R ^ cost g else 0) ≤
    (htResidueDensity * (R ^ 570411 *
      geo ((Low2752T2.J.B : ℝ) / Tt) 1328199 (fun t => R ^ t *
        step R (Low2752T2.J.b + 1) Low2752T2.J.C
          (ordinate Low2752T2.c8.table) (ordinate Low2752T2.c8.table) t))) *
      (𝔼 g : D → BitVec 256, if E g then (1 : ℝ) else 0) := by
  dsimp only
  have hR1 : 1 ≤ blockRate BUDGET_SIGN := blockRate_one _
  have hzn : blockRate BUDGET_SIGN * S ≤ (Uniform2752.ChildRepair.zn : ℝ) := by
    change Alias29.Signing.rate 3744996 * S ≤ _; exact zS_rate.1
  have htabL := (Low2752T2.childL (blockRate BUDGET_SIGN) hR1 hzn).2
  have htabR := (Low2752T2.childR (blockRate BUDGET_SIGN) hR1 hzn).2
  have hvl : Low2752T2.c8.shape.valid = true := by decide
  have hl_out : Low2752T2.c8.shape.out = 10988 := by decide
  have hLpart : ∀ g, (E g ∧ succ3 g ∧ Good3 g) ↔ ∃ a, Cyl (S_pre a) (v_pre a) g ∧ succ3 g ∧ Good3 g :=
    fun g => by constructor
                · rintro ⟨hE, hs, hg⟩; obtain ⟨a, ha⟩ := (hpart g).mp hE; exact ⟨a, ha, hs, hg⟩
                · rintro ⟨a, ha, hs, hg⟩; exact ⟨(hpart g).mpr ⟨a, ha⟩, hs, hg⟩
  have hLdisj : ∀ a b g, (Cyl (S_pre a) (v_pre a) g ∧ succ3 g ∧ Good3 g) →
      (Cyl (S_pre b) (v_pre b) g ∧ succ3 g ∧ Good3 g) → a = b :=
    fun a b g ha hb => hdisj a b g ha.1 hb.1
  rw [expect_of_disjoint_cyl_partition (fun g => E g ∧ succ3 g ∧ Good3 g)
        (fun a g => Cyl (S_pre a) (v_pre a) g ∧ succ3 g ∧ Good3 g) hLpart hLdisj,
      expect_of_disjoint_cyl_partition E (fun a g => Cyl (S_pre a) (v_pre a) g) hpart hdisj,
      Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  have hcyl := ht_cylinder_couple_le (S_pre a) (v_pre a) succ3 Good3 cost
    (l := 3) (c := carry a) (setup := 570411) (wt := 2)
    (b := Low2752T2.J.b) (C := Low2752T2.J.C) (O := 1328199)
    (shL := Low2752T2.c8.shape) (shR := Low2752T2.c8.shape)
    (A := Low2752T2.c8.table) (B := Low2752T2.c8.table)
    (by decide) (hcarry a) hvl hvl hl_out hl_out
    ht2_modsBounded ht2_resCoords_le htabL htabR (T_steps a) (stepReq a) (hcost a)
  rw [ht2_screened_B] at hcyl
  exact hcyl

#print axioms expect_resMod_le
#print axioms expect_residue_density_prod
#print axioms expect_residue_density_le
#print axioms expect_resTree_density_le
#print axioms levels_ideal_moment_le
#print axioms levels_root_step_le
#print axioms screened_accept_mean
#print axioms expect_priced_sum_marginal
#print axioms ht_cylinder_couple_projected_le
#print axioms ht_cylinder_couple_le
#print axioms ht0_hcouple_concrete
#print axioms ht1_hcouple_concrete
#print axioms ht2_hcouple_concrete

end
end Alias29.U2752.LogCap.Price
