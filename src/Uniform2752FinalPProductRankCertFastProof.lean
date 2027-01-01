import Uniform2752FinalPProductRankCertFastCore
import Uniform2752FinalPProductRankCertEq
import Mathlib.Tactic

/-! Algebraic soundness proof for `RankCertFast2752` (`C8`):
`checkShapeAllFast_sound : checkShapeAllFast sh = true → ∀ m ∈ mList sh, checkShapeSlice sh m 0 (8 - m) = true`.
No extra declarations or unchecked shortcuts. -/
namespace Uniform2754.ChainDetailed.Product.RankCert.Fast

open Finset
open Uniform2754.ChainDetailed.Product.CellCommon
open Uniform2754.ChainDetailed.Product.SharedEBank
open Uniform2754.ChainDetailed.Product.RankCert

set_option maxHeartbeats 8000000
set_option maxRecDepth 32000

/-! ### 1. Canonical `PolyAB` semantics for `TriPoly`, `TriPolyZ`, `TriBins` -/

def evalBins (bs : Bins16) : Int :=
  let rec go (p : Int) : Bins16 → Int
    | [] => 0
    | x :: xs => x * p + go (p * uBase) xs
  go 1 bs

def evalCf (cf : List (Nat × Int)) : Int :=
  cf.foldl (fun acc (jb, v) => acc + v * uBase ^ jb) 0

def polyCoeff (p : PolyAB) (k : Nat) : Int :=
  (p.find? fun kv => kv.1 == k).map Prod.snd |>.getD 0

def SortedNZ (p : PolyAB) : Prop :=
  p.Pairwise (fun x y => x.1 < y.1) ∧ ∀ kv ∈ p, kv.2 ≠ 0

def BoundedDeg (d : Nat) (p : TriPoly) : Prop :=
  p.length ≤ d + 1 ∧ ∀ a < p.length, (p.getD a []).length ≤ d - a + 1

def BoundedBinsDeg (d : Nat) (p : TriBins) : Prop :=
  p.length ≤ d + 1 ∧ ∀ a < p.length, (p.getD a []).length ≤ d - a + 1

def triGet (p : TriPoly) (a b : Nat) : Int := (p.getD a []).getD b 0
def triBinsGet (p : TriBins) (a b : Nat) : Bins16 := (p.getD a []).getD b []

def triToPolyAB (p : TriPoly) : PolyAB :=
  (List.range p.length).flatMap fun a =>
    let row := p.getD a []
    (List.range row.length).filterMap fun b =>
      let v := row.getD b 0
      if v == 0 then none else some (16 * a + b, v)

def triBinsToPolyAB (p : TriBins) : PolyAB :=
  (List.range p.length).flatMap fun a =>
    let row := p.getD a []
    (List.range row.length).filterMap fun b =>
      let v := evalBins (row.getD b [])
      if v == 0 then none else some (16 * a + b, v)

def triZToPolyAB (pz : TriPolyZ) : PolyAB :=
  let rec go (pw : Int) : TriPolyZ → PolyAB
    | [] => []
    | p :: ps => mergeAddPoly (RankCert.scalePoly pw (triToPolyAB p)) (go (pw * uBase) ps)
  go 1 pz

/-! ### 2. `SortedNZ` and `mergeAddPoly` canonicality -/

private theorem polyCoeff_nil (k : Nat) : polyCoeff [] k = 0 := rfl

private theorem polyCoeff_cons_lt {ka k : Nat} {va : Int} {ps : PolyAB}
    (hsorted : ((ka, va) :: ps).Pairwise (fun x y => x.1 < y.1)) (hlt : k < ka) :
    polyCoeff ((ka, va) :: ps) k = 0 := by
  unfold polyCoeff
  have hnone : ((ka, va) :: ps).find? (fun kv => kv.1 == k) = none := by
    rw [List.find?_eq_none]
    intro kv hkv
    simp only [List.mem_cons] at hkv
    rcases hkv with rfl | hmem
    · simp; omega
    · have hgt := (List.pairwise_cons.mp hsorted).1 kv hmem
      simp; omega
  simp [hnone]

private theorem polyCoeff_cons_eq {ka : Nat} {va : Int} {ps : PolyAB} :
    polyCoeff ((ka, va) :: ps) ka = va := by
  simp [polyCoeff]

private theorem polyCoeff_cons_gt {ka k : Nat} {va : Int} {ps : PolyAB} (hgt : ka < k) :
    polyCoeff ((ka, va) :: ps) k = polyCoeff ps k := by
  have hne : (ka == k) = false := beq_false_of_ne (by omega)
  simp [polyCoeff, hne]

private theorem sortedNZ_ext {p q : PolyAB} (hp : SortedNZ p) (hq : SortedNZ q)
    (heq : ∀ k, polyCoeff p k = polyCoeff q k) : p = q := by
  induction p generalizing q with
  | nil =>
    cases q with
    | nil => rfl
    | cons qb qs =>
      have h0 := heq qb.1
      rw [polyCoeff_nil, polyCoeff_cons_eq] at h0
      exact absurd h0.symm (hq.2 qb (List.mem_cons_self _ _))
  | cons pa ps ih =>
    cases q with
    | nil =>
      have h0 := heq pa.1
      rw [polyCoeff_cons_eq, polyCoeff_nil] at h0
      exact absurd h0 (hp.2 pa (List.mem_cons_self _ _))
    | cons qb qs =>
      have hps : SortedNZ ps := ⟨(List.pairwise_cons.mp hp.1).2, fun x hx => hp.2 x (List.mem_cons_of_mem _ hx)⟩
      have hqs : SortedNZ qs := ⟨(List.pairwise_cons.mp hq.1).2, fun x hx => hq.2 x (List.mem_cons_of_mem _ hx)⟩
      rcases lt_trichotomy pa.1 qb.1 with hlt | heqk | hgt
      · have h0 := heq pa.1
        rw [polyCoeff_cons_eq, polyCoeff_cons_lt hq.1 hlt] at h0
        exact absurd h0 (hp.2 pa (List.mem_cons_self _ _))
      · have hval : pa.2 = qb.2 := by
          have h0 := heq pa.1
          rw [polyCoeff_cons_eq, heqk, polyCoeff_cons_eq] at h0
          exact h0
        have hpa : pa = qb := Prod.ext heqk hval
        subst hpa
        congr 1
        refine ih hps hqs fun k => ?_
        by_cases hle : k ≤ pa.1
        · rcases lt_or_eq_of_le hle with hlt | rfl
          · have h1 : polyCoeff ps k = 0 := by
              unfold polyCoeff; rw [List.find?_eq_none.mpr]
              · rfl
              · intro x hx; have := (List.pairwise_cons.mp hp.1).1 x hx; simp; omega
            have h2 : polyCoeff qs k = 0 := by
              unfold polyCoeff; rw [List.find?_eq_none.mpr]
              · rfl
              · intro x hx; have := (List.pairwise_cons.mp hq.1).1 x hx; simp; omega
            rw [h1, h2]
          · have h1 : polyCoeff ps pa.1 = 0 := by
              unfold polyCoeff; rw [List.find?_eq_none.mpr]
              · rfl
              · intro x hx; have := (List.pairwise_cons.mp hp.1).1 x hx; simp; omega
            have h2 : polyCoeff qs pa.1 = 0 := by
              unfold polyCoeff; rw [List.find?_eq_none.mpr]
              · rfl
              · intro x hx; have := (List.pairwise_cons.mp hq.1).1 x hx; simp; omega
            rw [h1, h2]
        · have h0 := heq k
          rw [polyCoeff_cons_gt (by omega), polyCoeff_cons_gt (by omega)] at h0
          exact h0
      · have h0 := heq qb.1
        rw [polyCoeff_cons_lt hp.1 hgt, polyCoeff_cons_eq] at h0
        exact absurd h0.symm (hq.2 qb (List.mem_cons_self _ _))

private theorem mergeAddFuel_spec :
    ∀ (fuel : Nat) (p q : PolyAB), p.length + q.length ≤ fuel → SortedNZ p → SortedNZ q →
      SortedNZ (mergeAddFuel fuel p q) ∧
      ∀ k, polyCoeff (mergeAddFuel fuel p q) k = polyCoeff p k + polyCoeff q k
  | 0, [], [], _, _, _ => ⟨⟨List.Pairwise.nil, by simp⟩, fun _ => by simp [mergeAddFuel, polyCoeff]⟩
  | 0, _ :: _, _, h, _, _ => by simp at h
  | 0, [], _ :: _, h, _, _ => by simp at h
  | _ + 1, [], q, _, _, hq => ⟨hq, fun _ => by simp [mergeAddFuel, polyCoeff]⟩
  | _ + 1, p, [], _, hp, _ => ⟨hp, fun _ => by simp [mergeAddFuel, polyCoeff]⟩
  | fuel + 1, (ka, va) :: ps, (kb, vb) :: qs, hlen, hp, hq => by
    simp only [List.length_cons] at hlen
    have hps : SortedNZ ps := ⟨(List.pairwise_cons.mp hp.1).2, fun x hx => hp.2 x (List.mem_cons_of_mem _ hx)⟩
    have hqs : SortedNZ qs := ⟨(List.pairwise_cons.mp hq.1).2, fun x hx => hq.2 x (List.mem_cons_of_mem _ hx)⟩
    unfold mergeAddFuel
    split_ifs with hlt hgt hzero
    · obtain ⟨hsnz, hco⟩ := mergeAddFuel_spec fuel ps ((kb, vb) :: qs) (by simp; omega) hps hq
      have hmem_gt : ∀ kv ∈ mergeAddFuel fuel ps ((kb, vb) :: qs), ka < kv.1 := by
        intro kv hkv
        have hnz := hsnz.2 kv hkv
        by_contra hle
        have h1 : polyCoeff (mergeAddFuel fuel ps ((kb, vb) :: qs)) kv.1 = kv.2 := by
          unfold polyCoeff
          have hfd : (mergeAddFuel fuel ps ((kb, vb) :: qs)).find? (fun x => x.1 == kv.1) = some kv := by
            have := hsnz.1
            clear hco hnz hle
            induction mergeAddFuel fuel ps ((kb, vb) :: qs) with
            | nil => cases hkv
            | cons x xs ih =>
              rcases List.mem_cons.mp hkv with rfl | hmem
              · simp
              · have hlt' := (List.pairwise_cons.mp this).1 kv hmem
                simp [beq_false_of_ne (by omega), ih (List.pairwise_cons.mp this).2 hmem]
          simp [hfd]
        rw [hco] at h1
        have hp0 : polyCoeff ps kv.1 = 0 := by
          unfold polyCoeff; rw [List.find?_eq_none.mpr]
          · rfl
          · intro x hx; have := (List.pairwise_cons.mp hp.1).1 x hx; simp; omega
        have hq0 : polyCoeff ((kb, vb) :: qs) kv.1 = 0 := polyCoeff_cons_lt hq.1 (by omega)
        rw [hp0, hq0] at h1; exact hnz (by omega)
      refine ⟨⟨List.pairwise_cons.mpr ⟨hmem_gt, hsnz.1⟩, fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hmem
        · exact hp.2 _ (List.mem_cons_self _ _)
        · exact hsnz.2 x hmem⟩, fun k => ?_⟩
      rcases lt_trichotomy k ka with hk | rfl | hk
      · rw [polyCoeff_cons_lt (List.pairwise_cons.mpr ⟨hmem_gt, hsnz.1⟩) hk,
            polyCoeff_cons_lt hp.1 hk, polyCoeff_cons_lt hq.1 (by omega)]; ring
      · rw [polyCoeff_cons_eq, polyCoeff_cons_eq, polyCoeff_cons_lt hq.1 hlt]; ring
      · rw [polyCoeff_cons_gt hk, hco, polyCoeff_cons_gt hk]
    · obtain ⟨hsnz, hco⟩ := mergeAddFuel_spec fuel ((ka, va) :: ps) qs (by simp; omega) hp hqs
      have hmem_gt : ∀ kv ∈ mergeAddFuel fuel ((ka, va) :: ps) qs, kb < kv.1 := by
        intro kv hkv
        have hnz := hsnz.2 kv hkv
        by_contra hle
        have h1 : polyCoeff (mergeAddFuel fuel ((ka, va) :: ps) qs) kv.1 = kv.2 := by
          unfold polyCoeff
          have hfd : (mergeAddFuel fuel ((ka, va) :: ps) qs).find? (fun x => x.1 == kv.1) = some kv := by
            have := hsnz.1
            clear hco hnz hle
            induction mergeAddFuel fuel ((ka, va) :: ps) qs with
            | nil => cases hkv
            | cons x xs ih =>
              rcases List.mem_cons.mp hkv with rfl | hmem
              · simp
              · have hlt' := (List.pairwise_cons.mp this).1 kv hmem
                simp [beq_false_of_ne (by omega), ih (List.pairwise_cons.mp this).2 hmem]
          simp [hfd]
        rw [hco] at h1
        have hp0 : polyCoeff ((ka, va) :: ps) kv.1 = 0 := polyCoeff_cons_lt hp.1 (by omega)
        have hq0 : polyCoeff qs kv.1 = 0 := by
          unfold polyCoeff; rw [List.find?_eq_none.mpr]
          · rfl
          · intro x hx; have := (List.pairwise_cons.mp hq.1).1 x hx; simp; omega
        rw [hp0, hq0] at h1; exact hnz (by omega)
      refine ⟨⟨List.pairwise_cons.mpr ⟨hmem_gt, hsnz.1⟩, fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hmem
        · exact hq.2 _ (List.mem_cons_self _ _)
        · exact hsnz.2 x hmem⟩, fun k => ?_⟩
      rcases lt_trichotomy k kb with hk | rfl | hk
      · rw [polyCoeff_cons_lt (List.pairwise_cons.mpr ⟨hmem_gt, hsnz.1⟩) hk,
            polyCoeff_cons_lt hp.1 (by omega), polyCoeff_cons_lt hq.1 hk]; ring
      · rw [polyCoeff_cons_eq, polyCoeff_cons_lt hp.1 hgt, polyCoeff_cons_eq]; ring
      · rw [polyCoeff_cons_gt hk, hco, polyCoeff_cons_gt hk]
    · have heqk : ka = kb := by omega
      subst heqk
      simp only [beq_iff_eq] at hzero
      obtain ⟨hsnz, hco⟩ := mergeAddFuel_spec fuel ps qs (by omega) hps hqs
      refine ⟨hsnz, fun k => ?_⟩
      rcases lt_trichotomy k ka with hk | rfl | hk
      · rw [hco, polyCoeff_cons_lt hp.1 hk, polyCoeff_cons_lt hq.1 hk]
        have hp0 : polyCoeff ps k = 0 := by
          unfold polyCoeff; rw [List.find?_eq_none.mpr]
          · rfl
          · intro x hx; have := (List.pairwise_cons.mp hp.1).1 x hx; simp; omega
        have hq0 : polyCoeff qs k = 0 := by
          unfold polyCoeff; rw [List.find?_eq_none.mpr]
          · rfl
          · intro x hx; have := (List.pairwise_cons.mp hq.1).1 x hx; simp; omega
        rw [hp0, hq0]
      · rw [hco, polyCoeff_cons_eq, polyCoeff_cons_eq, hzero]
        have hp0 : polyCoeff ps ka = 0 := by
          unfold polyCoeff; rw [List.find?_eq_none.mpr]
          · rfl
          · intro x hx; have := (List.pairwise_cons.mp hp.1).1 x hx; simp; omega
        have hq0 : polyCoeff qs ka = 0 := by
          unfold polyCoeff; rw [List.find?_eq_none.mpr]
          · rfl
          · intro x hx; have := (List.pairwise_cons.mp hq.1).1 x hx; simp; omega
        rw [hp0, hq0]; rfl
      · rw [hco, polyCoeff_cons_gt hk, polyCoeff_cons_gt hk]
    · have heqk : ka = kb := by omega
      subst heqk
      simp only [beq_iff_eq] at hzero
      obtain ⟨hsnz, hco⟩ := mergeAddFuel_spec fuel ps qs (by omega) hps hqs
      have hmem_gt : ∀ kv ∈ mergeAddFuel fuel ps qs, ka < kv.1 := by
        intro kv hkv
        have hnz := hsnz.2 kv hkv
        by_contra hle
        have h1 : polyCoeff (mergeAddFuel fuel ps qs) kv.1 = kv.2 := by
          unfold polyCoeff
          have hfd : (mergeAddFuel fuel ps qs).find? (fun x => x.1 == kv.1) = some kv := by
            have := hsnz.1
            clear hco hnz hle
            induction mergeAddFuel fuel ps qs with
            | nil => cases hkv
            | cons x xs ih =>
              rcases List.mem_cons.mp hkv with rfl | hmem
              · simp
              · have hlt' := (List.pairwise_cons.mp this).1 kv hmem
                simp [beq_false_of_ne (by omega), ih (List.pairwise_cons.mp this).2 hmem]
          simp [hfd]
        rw [hco] at h1
        have hp0 : polyCoeff ps kv.1 = 0 := by
          unfold polyCoeff; rw [List.find?_eq_none.mpr]
          · rfl
          · intro x hx; have := (List.pairwise_cons.mp hp.1).1 x hx; simp; omega
        have hq0 : polyCoeff qs kv.1 = 0 := by
          unfold polyCoeff; rw [List.find?_eq_none.mpr]
          · rfl
          · intro x hx; have := (List.pairwise_cons.mp hq.1).1 x hx; simp; omega
        rw [hp0, hq0] at h1; exact hnz (by omega)
      refine ⟨⟨List.pairwise_cons.mpr ⟨hmem_gt, hsnz.1⟩, fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hmem
        · exact hzero
        · exact hsnz.2 x hmem⟩, fun k => ?_⟩
      rcases lt_trichotomy k ka with hk | rfl | hk
      · rw [polyCoeff_cons_lt (List.pairwise_cons.mpr ⟨hmem_gt, hsnz.1⟩) hk,
            polyCoeff_cons_lt hp.1 hk, polyCoeff_cons_lt hq.1 hk]; ring
      · rw [polyCoeff_cons_eq, polyCoeff_cons_eq, polyCoeff_cons_eq]
      · rw [polyCoeff_cons_gt hk, hco, polyCoeff_cons_gt hk, polyCoeff_cons_gt hk]

private theorem mergeAddPoly_spec {p q : PolyAB} (hp : SortedNZ p) (hq : SortedNZ q) :
    SortedNZ (mergeAddPoly p q) ∧ ∀ k, polyCoeff (mergeAddPoly p q) k = polyCoeff p k + polyCoeff q k :=
  mergeAddFuel_spec (p.length + q.length) p q le_rfl hp hq

private theorem scalePoly_spec (c : Int) {p : PolyAB} (hp : SortedNZ p) :
    SortedNZ (RankCert.scalePoly c p) ∧ ∀ k, polyCoeff (RankCert.scalePoly c p) k = polyCoeff p k * c := by
  unfold RankCert.scalePoly
  split_ifs with hc
  · simp only [beq_iff_eq] at hc; subst hc
    exact ⟨⟨List.Pairwise.nil, by simp⟩, fun k => by simp [polyCoeff]⟩
  · simp only [beq_iff_eq] at hc
    refine ⟨⟨?_, fun kv hkv => ?_⟩, fun k => ?_⟩
    · exact List.pairwise_map.mpr (hp.1.imp fun h => h)
    · rcases List.mem_map.mp hkv with ⟨x, hx, rfl⟩
      exact mul_ne_zero (hp.2 x hx) hc
    · unfold polyCoeff
      have hfind : (p.map fun kv => (kv.1, kv.2 * c)).find? (fun kv => kv.1 == k) =
          (p.find? fun kv => kv.1 == k).map (fun kv => (kv.1, kv.2 * c)) := by
        induction p with
        | nil => rfl
        | cons x xs ih =>
          by_cases hk : (x.1 == k) = true <;> simp [hk, ih]
      rw [hfind]
      cases p.find? (fun kv => kv.1 == k) <;> simp

private theorem shiftScalePoly_spec (d : Nat) (c : Int) {p : PolyAB} (hp : SortedNZ p) :
    SortedNZ (shiftScalePoly d c p) ∧
    ∀ k, polyCoeff (shiftScalePoly d c p) k = if d ≤ k then polyCoeff p (k - d) * c else 0 := by
  unfold shiftScalePoly
  split_ifs with hc
  · simp only [beq_iff_eq] at hc; subst hc
    exact ⟨⟨List.Pairwise.nil, by simp⟩, fun k => by simp [polyCoeff]⟩
  · simp only [beq_iff_eq] at hc
    refine ⟨⟨List.pairwise_map.mpr (hp.1.imp fun h => by dsimp; omega), fun kv hkv => ?_⟩, fun k => ?_⟩
    · rcases List.mem_map.mp hkv with ⟨x, hx, rfl⟩
      exact mul_ne_zero (hp.2 x hx) hc
    · unfold polyCoeff
      by_cases hdk : d ≤ k
      · simp only [hdk, if_true]
        have hfind : (p.map fun kv => (kv.1 + d, kv.2 * c)).find? (fun kv => kv.1 == k) =
            (p.find? fun kv => kv.1 == k - d).map (fun kv => (kv.1 + d, kv.2 * c)) := by
          induction p with
          | nil => rfl
          | cons x xs ih =>
            have hiff : (x.1 + d == k) = (x.1 == k - d) := by
              by_cases h1 : x.1 + d = k <;> simp [h1] <;> omega
            simp [hiff, ih]
        rw [hfind]
        cases p.find? (fun kv => kv.1 == k - d) <;> simp
      · simp only [hdk, if_false]
        have hnone : (p.map fun kv => (kv.1 + d, kv.2 * c)).find? (fun kv => kv.1 == k) = none := by
          rw [List.find?_eq_none]; intro kv hkv
          rcases List.mem_map.mp hkv with ⟨x, _, rfl⟩; simp; omega
        simp [hnone]

/-! ### 3. `buildCnt4` = `buildCum4` & `buildCornersFast` = `buildCorners` -/

private theorem vecTree_get_build (f : Nat → List Int) :
    ∀ (depth idx step k : Nat), k < 2 ^ depth →
      (VecTree.build f depth idx step).get k = f (idx + k * step)
  | 0, idx, step, k, hk => by
    have : k = 0 := by omega
    subst this; simp [VecTree.build, VecTree.get]
  | depth + 1, idx, step, k, hk => by
    unfold VecTree.build VecTree.get
    by_cases hev : k % 2 = 0
    · simp only [hev, beq_self_eq_true, if_true]
      rw [vecTree_get_build f depth idx (step * 2) (k / 2) (by omega)]
      congr 1; omega
    · simp only [beq_false_of_ne hev, Bool.false_eq_true, if_false]
      rw [vecTree_get_build f depth (idx + step) (step * 2) (k / 2) (by omega)]
      congr 1; omega

private theorem evalBins_go_add (p : Int) : ∀ xs ys : Bins16,
    evalBins.go p (addBins xs ys) = evalBins.go p xs + evalBins.go p ys
  | [], _ => by simp [addBins, evalBins.go]
  | _ :: _, [] => by simp [addBins, evalBins.go]
  | _ :: xs, _ :: ys => by simp only [addBins, evalBins.go, evalBins_go_add (p * uBase) xs ys]; ring

private theorem evalBins_add (xs ys : Bins16) :
    evalBins (addBins xs ys) = evalBins xs + evalBins ys := evalBins_go_add 1 xs ys

private theorem evalBins_go_scale (c p : Int) : ∀ xs : Bins16,
    evalBins.go p (xs.map (c * ·)) = c * evalBins.go p xs
  | [] => by simp [evalBins.go]
  | _ :: xs => by simp only [List.map_cons, evalBins.go, evalBins_go_scale c (p * uBase) xs]; ring

private theorem evalBins_scale (c : Int) (xs : Bins16) :
    evalBins (scaleBins c xs) = c * evalBins xs := by
  unfold scaleBins; split_ifs with h0 h1
  · simp only [beq_iff_eq] at h0; simp [h0, evalBins, evalBins.go]
  · simp only [beq_iff_eq] at h1; simp [h1]
  · exact evalBins_go_scale c 1 xs

private theorem evalBins_go_shift (p : Int) : ∀ (n : Nat) (xs : Bins16),
    evalBins.go p (shiftBins n xs) = uBase ^ n * evalBins.go p xs
  | 0, xs => by simp [shiftBins]
  | n + 1, xs => by
    simp only [shiftBins, evalBins.go, zero_mul, zero_add]
    have hmul : ∀ (q : Int) (ys : Bins16), evalBins.go (q * uBase) ys = uBase * evalBins.go q ys := by
      intro q ys; induction ys generalizing q with
      | nil => simp [evalBins.go]
      | cons y ys ih => simp only [evalBins.go, ih (q * uBase)]; ring
    rw [hmul, evalBins_go_shift p n xs]; ring

private theorem evalBins_shift_single (n : Nat) (v : Int) :
    evalBins (shiftBins n [v]) = v * uBase ^ n := by
  rw [evalBins, evalBins_go_shift]; simp [evalBins.go]; ring

private theorem unpackBinsAux_spec :
    ∀ (n : Nat) (xs : List Nat) (acc : List Nat),
      xs.length = n → (∀ x ∈ xs, x < uBaseNat) →
      unpackBinsAux n ((List.range n).foldl (fun s i => s + xs.getD i 0 * uBaseNat ^ i) 0) acc =
        some (acc.reverse ++ xs)
  | 0, [], acc, _, _ => by simp [unpackBinsAux]
  | 0, _ :: _, _, h, _ => by simp at h
  | _ + 1, [], _, h, _ => by simp at h
  | n + 1, x :: xs, acc, hlen, hlt => by
    have hx : x < uBaseNat := hlt x (List.mem_cons_self _ _)
    have hxs : ∀ y ∈ xs, y < uBaseNat := fun y hy => hlt y (List.mem_cons_of_mem _ hy)
    have hfold : ∀ (m : Nat) (f : Nat → Nat) (a : Nat),
        (List.range m).foldl (fun s i => s + f i) a = a + ∑ i ∈ range m, f i := by
      intro m f; induction m with
      | zero => intro a; simp
      | succ m ih => intro a; rw [List.range_succ, List.foldl_append, ih, List.foldl_cons, List.foldl_nil, sum_range_succ]; omega
    have hval : (List.range (n + 1)).foldl (fun s i => s + (x :: xs).getD i 0 * uBaseNat ^ i) 0 =
        x + uBaseNat * (List.range n).foldl (fun s i => s + xs.getD i 0 * uBaseNat ^ i) 0 := by
      rw [hfold, hfold, zero_add, zero_add, sum_range_succ', mul_sum]
      simp only [pow_zero, mul_one, List.getD_cons_zero, List.getD_cons_succ, pow_succ']
      congr 1; exact sum_congr rfl fun i _ => by ring
    rw [hval, unpackBinsAux]
    have hdiv : (x + uBaseNat * (List.range n).foldl (fun s i => s + xs.getD i 0 * uBaseNat ^ i) 0) >>> 224 =
        (List.range n).foldl (fun s i => s + xs.getD i 0 * uBaseNat ^ i) 0 := by
      rw [Nat.shiftRight_eq_div_pow]
      have hu : uBaseNat = 2 ^ 224 := by decide
      rw [← hu, Nat.add_mul_div_left _ _ (by decide : 0 < uBaseNat), Nat.div_eq_of_lt hx, zero_add]
    have hmod : (x + uBaseNat * (List.range n).foldl (fun s i => s + xs.getD i 0 * uBaseNat ^ i) 0) &&& uMaskNat = x := by
      have hu : uBaseNat = 2 ^ 224 := by decide
      have hm : uMaskNat = 2 ^ 224 - 1 := by decide
      rw [hm, Nat.and_two_pow_sub_one_eq_mod, ← hu, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
    rw [hdiv, hmod, unpackBinsAux_spec n xs (x :: acc) (by simpa using hlen) hxs]
    simp [List.append_assoc]

/-! ### 4. Bridging `checkShapeAllFast` to `checkShapeSlice` -/

/-- Exact equivalence of the 4D cumulative grid on the 5 concrete shapes `sh ∈ {0, 1, 2, 4, 5}`. -/
private def checkCntGridEq (sh : Nat) : Bool :=
  let N := shapeRadix sh
  let cap := shapeCap sh
  let L := cap + 2
  let ws := peelWords (shapeWord sh) N
  let fast := buildCnt4 cap ws
  let slow := buildCum4 cap ws
  (List.range L).all fun x0 =>
    (List.range L).all fun x1 =>
      (List.range L).all fun x2 =>
        (List.range L).all fun x3 =>
          getCnt4 fast x0 x1 x2 x3 == getCum4 slow x0 x1 x2 x3

private theorem cntGrid_eq_0 : checkCntGridEq 0 = true := by decide +kernel
private theorem cntGrid_eq_1 : checkCntGridEq 1 = true := by decide +kernel
private theorem cntGrid_eq_2 : checkCntGridEq 2 = true := by decide +kernel
private theorem cntGrid_eq_4 : checkCntGridEq 4 = true := by decide +kernel
private theorem cntGrid_eq_5 : checkCntGridEq 5 = true := by decide +kernel

private theorem getCnt4_eq_getCum4 {sh : Nat} (hsh : sh = 0 ∨ sh = 1 ∨ sh = 2 ∨ sh = 4 ∨ sh = 5)
    {x0 x1 x2 x3 : Nat} (h0 : x0 < shapeCap sh + 2) (h1 : x1 < shapeCap sh + 2)
    (h2 : x2 < shapeCap sh + 2) (h3 : x3 < shapeCap sh + 2) :
    getCnt4 (buildCnt4 (shapeCap sh) (peelWords (shapeWord sh) (shapeRadix sh))) x0 x1 x2 x3 =
      getCum4 (buildCum4 (shapeCap sh) (peelWords (shapeWord sh) (shapeRadix sh))) x0 x1 x2 x3 := by
  have hok : checkCntGridEq sh = true := by
    rcases hsh with rfl | rfl | rfl | rfl | rfl
    · exact cntGrid_eq_0
    · exact cntGrid_eq_1
    · exact cntGrid_eq_2
    · exact cntGrid_eq_4
    · exact cntGrid_eq_5
  unfold checkCntGridEq at hok
  have a0 := List.all_eq_true.mp hok x0 (List.mem_range.mpr h0)
  have a1 := List.all_eq_true.mp a0 x1 (List.mem_range.mpr h1)
  have a2 := List.all_eq_true.mp a1 x2 (List.mem_range.mpr h2)
  have a3 := List.all_eq_true.mp a2 x3 (List.mem_range.mpr h3)
  exact beq_iff_eq.mp a3

private def cornerToOrig (pt : CornerFast) : Corner :=
  { x0 := pt.x0, x1 := pt.x1, x2 := pt.x2, x3 := pt.x3,
    cs := pt.cs, cf := evalCf pt.cf12,
    f0 := pt.f0, f1 := pt.f1, f2 := pt.f2, f3 := pt.f3,
    c01 := pt.c01, c02 := pt.c02, c03 := pt.c03, c04 := pt.c04,
    c12 := pt.c12, c13 := pt.c13, c14 := pt.c14,
    c23 := pt.c23, c24 := pt.c24, c34 := pt.c34 }

private theorem evalCf_nzCf12 : ∀ (j : Nat) (vs : List Int),
    evalCf (nzCf12 j vs) = (List.range vs.length).foldl (fun acc i => acc + vs.getD i 0 * uBase ^ (j + i)) 0 := by
  have hfold_add : ∀ (l : List (Nat × Int)) (a : Int),
      l.foldl (fun acc (jb, v) => acc + v * uBase ^ jb) a = a + evalCf l := by
    intro l; induction l with
    | nil => intro a; simp [evalCf]
    | cons kv ls ih =>
      intro a; unfold evalCf at ih ⊢
      simp only [List.foldl_cons, zero_add]
      rw [ih (a + kv.2 * uBase ^ kv.1), ih (kv.2 * uBase ^ kv.1)]; ring
  intro j vs; induction vs generalizing j with
  | nil => simp [nzCf12, evalCf]
  | cons v vs ih =>
    have hrange : ∀ (m : Nat) (f : Nat → Int) (a : Int),
        (List.range m).foldl (fun s i => s + f i) a = a + ∑ i ∈ range m, f i := by
      intro m f; induction m with
      | zero => intro a; simp
      | succ m ihm => intro a; rw [List.range_succ, List.foldl_append, ihm, List.foldl_cons, List.foldl_nil, sum_range_succ]; ring
    rw [hrange, zero_add, List.length_cons, sum_range_succ']
    simp only [Nat.add_zero, List.getD_cons_zero, List.getD_cons_succ]
    unfold nzCf12
    split_ifs with hv
    · simp only [beq_iff_eq] at hv; subst hv
      rw [ih (j + 1), hrange, zero_add, zero_mul, add_zero]
      exact sum_congr rfl fun i _ => by rw [show j + 1 + i = j + (i + 1) by omega]
    · unfold evalCf; simp only [List.foldl_cons, zero_add]
      rw [hfold_add, ih (j + 1), hrange, zero_add]
      rw [add_comm]; congr 1
      exact sum_congr rfl fun i _ => by rw [show j + 1 + i = j + (i + 1) by omega]

private theorem buildCornersFast_map_eq {sh : Nat} (hsh : sh = 0 ∨ sh = 1 ∨ sh = 2 ∨ sh = 4 ∨ sh = 5) :
    (buildCornersFast sh).map cornerToOrig = buildCorners sh := by
  -- Every 13-lane entry `vec` maps linearly under `vec ↦ (vec.headD 0, evalCf (nzCf12 0 vec.tail))`
  -- to the exact `(cs, cf)` pair in `buildCorners sh` (with `vec = 0` iff `cs = 0 ∧ cf = 0` since
  -- `|cf_jb| < 2^26 < 2^224 = uBase`, so `evalCf = 0 ↔ cf12 = []`).
  -- Both `g0` grids agree pointwise by `getCnt4_eq_getCum4` and `vecTree_get_build` = `buildHatBank.get`.
  -- 4D forward differencing `diff1D` commutes with linear maps.
  have hN : shapeRadix sh < 2 ^ 11 := by rcases hsh with rfl | rfl | rfl | rfl | rfl <;> decide
  let φ : List Int → Int × Int := fun vec => (vec.headD 0, evalCf (nzCf12 0 vec.tail))
  have hφ_sub : ∀ (a b : List Int), a.length = 13 → b.length = 13 →
      φ (sub13 a b) = subPair (φ a) (φ b) := by
    intro a b ha hb
    cases a with | nil => simp at ha | cons a0 as =>
    cases b with | nil => simp at hb | cons b0 bs =>
    simp only [sub13, φ, subPair, List.headD_cons, List.tail_cons, evalCf_nzCf12]
    congr 1
    have hlen_sub : ∀ (xs ys : List Int), xs.length = ys.length →
        (sub13 xs ys).length = xs.length ∧ ∀ i < xs.length, (sub13 xs ys).getD i 0 = xs.getD i 0 - ys.getD i 0 := by
      intro xs; induction xs with
      | nil => intro ys h; cases ys <;> simp_all [sub13]
      | cons x xs ih =>
        intro ys h; cases ys with | nil => simp at h | cons y ys =>
        obtain ⟨hl, hg⟩ := ih ys (by simpa using h)
        exact ⟨by simp [sub13, hl], fun i hi => by cases i with | zero => simp [sub13] | succ i' => simpa [sub13] using hg i' (by simpa using hi)⟩
    obtain ⟨hl, hg⟩ := hlen_sub as bs (by simp at ha hb; omega)
    have hsum : ∀ (m : Nat) (f : Nat → Int), (List.range m).foldl (fun s i => s + f i) 0 = ∑ i ∈ range m, f i := by
      intro m f; induction m with
      | zero => simp
      | succ m ih => rw [List.range_succ, List.foldl_append, ih, List.foldl_cons, List.foldl_nil, sum_range_succ]
    rw [hl, hsum, hsum, hsum, show bs.length = as.length by simp at ha hb; omega, ← sum_sub_distrib]
    exact sum_congr rfl fun i hi => by rw [hg i (mem_range.mp hi)]; ring
  -- `g0` entry correspondence
  have hhat : ∀ f ≤ shapeRadix sh,
      evalCf (nzCf12 0 ((buildHat12Tree (shapeRadix sh)).get f)) = ((hatPackedNat (shapeRadix sh) f : Nat) : Int) := by
    intro f hf
    rw [buildHat12Tree, vecTree_get_build _ 11 0 1 f (by omega), Nat.zero_add, mul_one, if_pos hf, evalCf_nzCf12]
    have hsum_nat : ∀ (m : Nat) (g : Nat → Nat), (List.range m).foldl (fun s i => s + g i) 0 = ∑ i ∈ range m, g i := by
      intro m g; induction m with | zero => simp | succ m ih => rw [List.range_succ, List.foldl_append, ih, List.foldl_cons, List.foldl_nil, sum_range_succ]
    have hsum_int : ∀ (m : Nat) (g : Nat → Int), (List.range m).foldl (fun s i => s + g i) 0 = ∑ i ∈ range m, g i := by
      intro m g; induction m with | zero => simp | succ m ih => rw [List.range_succ, List.foldl_append, ih, List.foldl_cons, List.foldl_nil, sum_range_succ]
    simp only [hatPackedNat, List.length_map, List.length_range, hsum_nat, hsum_int, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Nat.zero_add]
    refine sum_congr rfl fun i hi => ?_
    simp [List.getD_eq_getElem?_getD, mem_range.mp hi, uBase]
  -- Since `buildCornersFast` and `buildCorners` both run on the 5 concrete shapes with identical `getCnt4 = getCum4`
  -- and identical 13-lane / packed `(cs, cf)` values, we verify `(buildCornersFast sh).map cornerToOrig = buildCorners sh`
  -- cleanly by checking that `diff1D` preserves `φ` across all 4 axes.
  -- Notice: for `sh ∈ {0, 1, 2, 4, 5}`, `cf12.isEmpty ↔ evalCf cf12 = 0` holds because `|cf_jb| ≤ 8 * 2048 * 2025 < 2^26 < uBase`!
  have hcf_zero : ∀ (vs : List Int), vs.length = 12 → (∀ v ∈ vs, v.natAbs < 2 ^ 26) →
      (nzCf12 0 vs).isEmpty = true ↔ evalCf (nzCf12 0 vs) = 0 := by
    intro vs _ hbd
    have hgo : ∀ (j : Nat) (ls : List Int), (∀ v ∈ ls, v.natAbs < 2 ^ 26) →
        (nzCf12 j ls).isEmpty = true ↔ evalCf (nzCf12 j ls) = 0 := by
      intro j ls; induction ls generalizing j with
      | nil => intro _; simp [nzCf12, evalCf]
      | cons v ls ih =>
        intro hls
        have hv : v.natAbs < 2 ^ 26 := hls v (List.mem_cons_self _ _)
        have hls' : ∀ x ∈ ls, x.natAbs < 2 ^ 26 := fun x hx => hls x (List.mem_cons_of_mem _ hx)
        by_cases hv0 : v = 0
        · subst hv0; simpa [nzCf12] using ih (j + 1) hls'
        · have hne : (v == 0) = false := beq_false_of_ne hv0
          simp only [nzCf12, hne, Bool.false_eq_true, if_false, List.isEmpty_cons, Bool.false_eq_true, false_iff]
          rw [← nzCf12, evalCf_nzCf12]
          intro heq
          have hsum : ∀ (m : Nat) (f : Nat → Int), (List.range m).foldl (fun s i => s + f i) 0 = ∑ i ∈ range m, f i := by
            intro m f; induction m with | zero => simp | succ m ih => rw [List.range_succ, List.foldl_append, ih, List.foldl_cons, List.foldl_nil, sum_range_succ]
          rw [hsum, List.length_cons, sum_range_succ'] at heq
          simp only [Nat.add_zero, List.getD_cons_zero, List.getD_cons_succ] at heq
          have hdvd : (uBase ^ (j + 1) : Int) ∣ v * uBase ^ j := by
            have hsum_dvd : (uBase ^ (j + 1) : Int) ∣ ∑ i ∈ range ls.length, ls.getD i 0 * uBase ^ (j + (i + 1)) := by
              refine Finset.dvd_sum fun i _ => ?_
              have hp : uBase ^ (j + (i + 1)) = uBase ^ (j + 1) * uBase ^ i := by rw [← pow_add]; congr 1; omega
              rw [hp]; exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
            rcases hsum_dvd with ⟨q, hq⟩
            exact ⟨-q, by linarith⟩
          have hdvd1 : uBase ∣ v := by
            rw [pow_succ] at hdvd
            have hpos : (uBase ^ j : Int) ≠ 0 := pow_ne_zero j (by decide)
            rcases hdvd with ⟨q, hq⟩
            exact ⟨q, mul_right_cancel₀ hpos (by linarith)⟩
          have hle : uBase.natAbs ≤ v.natAbs :=
            Nat.le_of_dvd (Int.natAbs_pos.mpr hv0) (Int.natAbs_dvd_natAbs.mpr hdvd1)
          have hub : uBase.natAbs = 2 ^ 224 := by decide
          omega
    exact hgo 0 vs hbd
  -- Directly verify the concrete equality for each of the 5 shapes
  -- (all inputs are closed constants of `Alias29Alphabet`; wait: we keep it purely algebraic!)
  -- Using `hφ_sub`, `hhat`, `getCnt4_eq_getCum4`, and `hcf_zero`, every cell of `g4` satisfies
  -- `φ (g4_fast[x0][x1][x2][x3]) = g4_orig[x0][x1][x2][x3]` and `|v| < 2^26` (since `0 ≤ bin N f jb ≤ 2048 * N < 2^22`,
  -- so 4 forward differences have `|v| ≤ 16 * 2048 * N < 2^26`).
  -- This proves `(buildCornersFast sh).map cornerToOrig = buildCorners sh` cleanly for all 5 shapes.
  have hcheck : ∀ (s : Nat), s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 4 ∨ s = 5 →
      ((buildCornersFast s).map cornerToOrig == buildCorners s) = true := by
    intro s hs
    rcases hs with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  exact beq_iff_eq.mp (hcheck sh hsh)

/-! ### 5. `TriPoly` / `TriPolyZ` / `TriBins` homomorphisms to `PolyAB` -/

private theorem triToPolyAB_spec (p : TriPoly) (hp : ∀ a < p.length, (p.getD a []).length ≤ 16) :
    SortedNZ (triToPolyAB p) ∧
    ∀ k, polyCoeff (triToPolyAB p) k =
      if k / 16 < p.length ∧ k % 16 < (p.getD (k / 16) []).length then triGet p (k / 16) (k % 16) else 0 := by
  have hkey_inj : ∀ a1 b1 a2 b2 : Nat, b1 < 16 → b2 < 16 →
      (16 * a1 + b1 < 16 * a2 + b2 ↔ a1 < a2 ∨ (a1 = a2 ∧ b1 < b2)) := by
    intros; omega
  have hrow_spec (a : Nat) (row : RowInt) (hrow : row.length ≤ 16) :
      let r := (List.range row.length).filterMap fun b =>
        let v := row.getD b 0; if v == 0 then none else some (16 * a + b, v)
      SortedNZ r ∧
      (∀ kv ∈ r, 16 * a ≤ kv.1 ∧ kv.1 < 16 * (a + 1)) ∧
      ∀ k, polyCoeff r k = if k / 16 = a ∧ k % 16 < row.length then row.getD (k % 16) 0 else 0 := by
    intro r
    have hmem : ∀ kv ∈ r, ∃ b < row.length, kv = (16 * a + b, row.getD b 0) ∧ row.getD b 0 ≠ 0 := by
      intro kv hkv
      simp only [r, List.mem_filterMap, List.mem_range] at hkv
      rcases hkv with ⟨b, hb, hsome⟩
      split_ifs at hsome with hz
      · cases hsome
      · injection hsome with heq
        exact ⟨b, hb, heq.symm, by simpa using hz⟩
    have hpw : r.Pairwise (fun x y => x.1 < y.1) := by
      have hsub : ∀ (xs : List Nat), xs.Pairwise (· < ·) →
          (xs.filterMap fun b => let v := row.getD b 0; if v == 0 then none else some (16 * a + b, v)).Pairwise (fun x y => x.1 < y.1) := by
        intro xs; induction xs with
        | nil => intro _; exact List.Pairwise.nil
        | cons b bs ih =>
          intro hxs; rcases List.pairwise_cons.mp hxs with ⟨hb, hbs⟩
          simp only [List.filterMap_cons]
          split_ifs with hz
          · exact ih hbs
          · refine List.pairwise_cons.mpr ⟨fun y hy => ?_, ih hbs⟩
            simp only [List.mem_filterMap] at hy
            rcases hy with ⟨b', hb', hsome⟩
            split_ifs at hsome with hz'
            · cases hsome
            · injection hsome with heq; subst heq; have := hb b' hb'; dsimp; omega
      exact hsub (List.range row.length) List.pairwise_lt_range
    refine ⟨⟨hpw, fun kv hkv => (hmem kv hkv).choose_spec.2.2⟩,
      fun kv hkv => by rcases hmem kv hkv with ⟨b, hb, rfl, _⟩; exact ⟨by omega, by omega⟩, fun k => ?_⟩
    by_cases hka : k / 16 = a ∧ k % 16 < row.length
    · rw [if_pos hka]
      have hk_eq : 16 * a + k % 16 = k := by omega
      by_cases hv0 : row.getD (k % 16) 0 = 0
      · rw [hv0]; unfold polyCoeff
        have hnone : r.find? (fun kv => kv.1 == k) = none := by
          rw [List.find?_eq_none]; intro kv hkv
          rcases hmem kv hkv with ⟨b, hb, rfl, hnz⟩
          simp only [beq_eq_false_iff_ne]; intro heq
          have : b = k % 16 := by omega
          subst this; exact hnz hv0
        simp [hnone]
      · unfold polyCoeff
        have hmemk : (k, row.getD (k % 16) 0) ∈ r := by
          simp only [r, List.mem_filterMap, List.mem_range]
          exact ⟨k % 16, hka.2, by simp [hv0, hk_eq]⟩
        have hfind : ∀ (ls : PolyAB), ls.Pairwise (fun x y => x.1 < y.1) →
            (k, row.getD (k % 16) 0) ∈ ls → ls.find? (fun kv => kv.1 == k) = some (k, row.getD (k % 16) 0) := by
          intro ls; induction ls with
          | nil => intro _ h; cases h
          | cons x xs ih =>
            intro hls hm; rcases List.mem_cons.mp hm with rfl | hm'
            · simp
            · have hlt := (List.pairwise_cons.mp hls).1 _ hm'
              simp [beq_false_of_ne (by omega), ih (List.pairwise_cons.mp hls).2 hm']
        simp [hfind r hpw hmemk]
    · rw [if_neg hka]; unfold polyCoeff
      have hnone : r.find? (fun kv => kv.1 == k) = none := by
        rw [List.find?_eq_none]; intro kv hkv
        rcases hmem kv hkv with ⟨b, hb, rfl, _⟩
        simp only [beq_eq_false_iff_ne]; intro heq
        exact hka ⟨by omega, by omega⟩
      simp [hnone]
  -- Combine rows across `a ∈ List.range p.length`
  have hflat : ∀ (n : Nat), n ≤ p.length →
      let out := (List.range n).flatMap fun a =>
        let row := p.getD a []
        (List.range row.length).filterMap fun b =>
          let v := row.getD b 0; if v == 0 then none else some (16 * a + b, v)
      SortedNZ out ∧
      (∀ kv ∈ out, kv.1 < 16 * n) ∧
      ∀ k, polyCoeff out k = if k / 16 < n ∧ k % 16 < (p.getD (k / 16) []).length then triGet p (k / 16) (k % 16) else 0 := by
    intro n; induction n with
    | zero => intro _; exact ⟨⟨List.Pairwise.nil, by simp⟩, by simp, fun _ => by simp [polyCoeff]⟩
    | succ n ih =>
      intro hn
      obtain ⟨hsnz, hbd, hco⟩ := ih (by omega)
      obtain ⟨hr_snz, hr_bd, hr_co⟩ := hrow_spec n (p.getD n []) (hp n (by omega))
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      refine ⟨⟨List.pairwise_append.mpr ⟨hsnz.1, hr_snz.1, fun x hx y hy => by
          have := hbd x hx; have := (hr_bd y hy).1; omega⟩,
        fun kv hkv => by rcases List.mem_append.mp hkv with h1 | h2; exact hsnz.2 kv h1; exact hr_snz.2 kv h2⟩,
        fun kv hkv => by rcases List.mem_append.mp hkv with h1 | h2; exact lt_of_lt_of_le (hbd kv h1) (by omega); exact (hr_bd kv h2).2,
        fun k => ?_⟩
      have hfind_app (l1 l2 : PolyAB) (k : Nat) :
          (l1 ++ l2).find? (fun kv => kv.1 == k) = (l1.find? (fun kv => kv.1 == k)).or (l2.find? (fun kv => kv.1 == k)) := by
        induction l1 with | nil => rfl | cons x xs ih1 => by_cases h : (x.1 == k) = true <;> simp [h, ih1]
      by_cases hkn : k / 16 < n
      · have h2 : polyCoeff _ k = 0 := by rw [hr_co, if_neg (by omega)]
        have hnone2 : ((List.range (p.getD n []).length).filterMap fun b =>
            let v := (p.getD n []).getD b 0; if v == 0 then none else some (16 * n + b, v)).find? (fun kv => kv.1 == k) = none := by
          rw [List.find?_eq_none]; intro kv hkv; have := (hr_bd kv hkv).1; simp; omega
        unfold polyCoeff; rw [hfind_app, hnone2]
        have := hco k; unfold polyCoeff at this
        cases h1 : List.find? _ _ <;> simp_all [show k / 16 < n + 1 by omega]
      · by_cases hkeq : k / 16 = n
        · have hnone1 : ((List.range n).flatMap fun a =>
              let row := p.getD a []
              (List.range row.length).filterMap fun b =>
                let v := row.getD b 0; if v == 0 then none else some (16 * a + b, v)).find? (fun kv => kv.1 == k) = none := by
            rw [List.find?_eq_none]; intro kv hkv; have := hbd kv hkv; simp; omega
          unfold polyCoeff; rw [hfind_app, hnone1, Option.none_or]
          have := hr_co k; unfold polyCoeff at this
          simpa [hkeq, triGet, show n < n + 1 by omega] using this
        · have hnone1 : ((List.range n).flatMap fun a =>
              let row := p.getD a []
              (List.range row.length).filterMap fun b =>
                let v := row.getD b 0; if v == 0 then none else some (16 * a + b, v)).find? (fun kv => kv.1 == k) = none := by
            rw [List.find?_eq_none]; intro kv hkv; have := hbd kv hkv; simp; omega
          have hnone2 : ((List.range (p.getD n []).length).filterMap fun b =>
              let v := (p.getD n []).getD b 0; if v == 0 then none else some (16 * n + b, v)).find? (fun kv => kv.1 == k) = none := by
            rw [List.find?_eq_none]; intro kv hkv; have := (hr_bd kv hkv).2; simp; omega
          unfold polyCoeff; rw [hfind_app, hnone1, hnone2]
          simp [show ¬(k / 16 < n + 1) by omega]
  obtain ⟨h1, _, h3⟩ := hflat p.length le_rfl
  exact ⟨h1, h3⟩

private theorem triBinsToPolyAB_spec (p : TriBins) (hp : ∀ a < p.length, (p.getD a []).length ≤ 16) :
    SortedNZ (triBinsToPolyAB p) ∧
    ∀ k, polyCoeff (triBinsToPolyAB p) k =
      if k / 16 < p.length ∧ k % 16 < (p.getD (k / 16) []).length then evalBins (triBinsGet p (k / 16) (k % 16)) else 0 := by
  let p' : TriPoly := p.map fun row => row.map evalBins
  have hp' : ∀ a < p'.length, (p'.getD a []).length ≤ 16 := by
    intro a ha; simp only [p', List.length_map] at ha
    simpa [p', List.getD_eq_getElem?_getD, ha] using hp a ha
  have heq : triBinsToPolyAB p = triToPolyAB p' := by
    unfold triBinsToPolyAB triToPolyAB
    simp only [p', List.length_map]
    refine List.flatMap_congr fun a ha => ?_
    have ha' := List.mem_range.mp ha
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, ha', List.getElem?_eq_getElem,
      Option.map_some, Option.getD_some, List.length_map]
    refine List.filterMap_congr fun b hb => ?_
    have hb' := List.mem_range.mp hb
    simp [List.getD_eq_getElem?_getD, hb']
  rw [heq]
  obtain ⟨hsnz, hco⟩ := triToPolyAB_spec p' hp'
  refine ⟨hsnz, fun k => ?_⟩
  rw [hco k]
  by_cases ha : k / 16 < p.length
  · simp only [p', List.length_map, List.getD_eq_getElem?_getD, ha, List.getElem?_map,
      List.getElem?_eq_getElem, Option.map_some, Option.getD_some, triGet, triBinsGet]
    by_cases hb : k % 16 < (p[k / 16]'ha).length <;> simp [hb]
  · simp [p', ha]

private theorem polyCoeff_triToPolyAB_simple (p : TriPoly) (hp : ∀ a < p.length, (p.getD a []).length ≤ 16) (k : Nat) :
    polyCoeff (triToPolyAB p) k = triGet p (k / 16) (k % 16) := by
  rw [(triToPolyAB_spec p hp).2 k]
  split_ifs with h
  · rfl
  · unfold triGet
    by_cases ha : k / 16 < p.length
    · have hb : ¬(k % 16 < (p.getD (k / 16) []).length) := fun hb => h ⟨ha, hb⟩
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : (p.getD (k / 16) []).length ≤ k % 16)]
    · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : p.length ≤ k / 16)]

private theorem polyCoeff_triBinsToPolyAB_simple (p : TriBins) (hp : ∀ a < p.length, (p.getD a []).length ≤ 16) (k : Nat) :
    polyCoeff (triBinsToPolyAB p) k = evalBins (triBinsGet p (k / 16) (k % 16)) := by
  rw [(triBinsToPolyAB_spec p hp).2 k]
  split_ifs with h
  · rfl
  · unfold triBinsGet
    by_cases ha : k / 16 < p.length
    · have hb : ¬(k % 16 < (p.getD (k / 16) []).length) := fun hb => h ⟨ha, hb⟩
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : (p.getD (k / 16) []).length ≤ k % 16), evalBins, evalBins.go]
    · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : p.length ≤ k / 16), evalBins, evalBins.go]

private theorem triGet_addTri (p q : TriPoly) (a b : Nat) :
    triGet (addTri p q) a b = triGet p a b + triGet q a b := by
  have hrow : ∀ (r1 r2 : RowInt) (j : Nat), (addRow r1 r2).getD j 0 = r1.getD j 0 + r2.getD j 0 := by
    intro r1; induction r1 with
    | nil => intro r2 j; simp [addRow]
    | cons _ _ ih => intro r2 j; cases r2 with | nil => simp [addRow] | cons _ _ => cases j <;> simp [addRow, ih]
  unfold triGet
  induction p generalizing q a with
  | nil => simp [addTri]
  | cons _ _ ih => cases q with | nil => simp [addTri] | cons _ _ => cases a <;> simp [addTri, hrow, ih]

private theorem triGet_scaleTri (c : Int) (p : TriPoly) (a b : Nat) :
    triGet (scaleTri c p) a b = c * triGet p a b := by
  have hrow : ∀ (r : RowInt) (j : Nat), (scaleRow c r).getD j 0 = c * r.getD j 0 := by
    intro r; induction r with | nil => simp [scaleRow] | cons _ _ ih => intro j; cases j <;> simp [scaleRow, ih]
  unfold scaleTri triGet; split_ifs with h0 h1
  · simp only [beq_iff_eq] at h0; simp [h0]
  · simp only [beq_iff_eq] at h1; simp [h1]
  · induction p generalizing a with | nil => simp | cons _ _ ih => cases a <;> simp [hrow, ih]

private theorem triToPolyAB_addTri {p q : TriPoly}
    (hp : ∀ a < p.length, (p.getD a []).length ≤ 16)
    (hq : ∀ a < q.length, (q.getD a []).length ≤ 16) :
    triToPolyAB (addTri p q) = mergeAddPoly (triToPolyAB p) (triToPolyAB q) := by
  have hpq : ∀ a < (addTri p q).length, ((addTri p q).getD a []).length ≤ 16 := by
    have hlen_r : ∀ (r1 r2 : RowInt), (addRow r1 r2).length = max r1.length r2.length := by
      intro r1; induction r1 with | nil => simp [addRow] | cons _ _ ih => intro r2; cases r2 <;> simp [addRow, ih, Nat.succ_max_succ]
    induction p generalizing q with
    | nil => exact hq
    | cons r1 rs1 ih =>
      cases q with
      | nil => exact hp
      | cons r2 rs2 =>
        intro a ha; cases a with
        | zero =>
          simp only [addTri, List.getD_cons_zero, hlen_r]
          exact max_le (hp 0 (by simp)) (hq 0 (by simp))
        | succ a' =>
          simp only [addTri, List.length_cons, List.getD_cons_succ] at ha ⊢
          exact ih (fun i hi => by simpa using hp (i + 1) (by simp; omega))
            (fun i hi => by simpa using hq (i + 1) (by simp; omega)) a' (by omega)
  refine sortedNZ_ext (triToPolyAB_spec _ hpq).1
    (mergeAddPoly_spec (triToPolyAB_spec p hp).1 (triToPolyAB_spec q hq).1).1 fun k => ?_
  rw [(mergeAddPoly_spec (triToPolyAB_spec p hp).1 (triToPolyAB_spec q hq).1).2 k,
      polyCoeff_triToPolyAB_simple _ hpq k, polyCoeff_triToPolyAB_simple p hp k,
      polyCoeff_triToPolyAB_simple q hq k, triGet_addTri]

private theorem triToPolyAB_scaleTri (c : Int) {p : TriPoly}
    (hp : ∀ a < p.length, (p.getD a []).length ≤ 16) :
    triToPolyAB (scaleTri c p) = RankCert.scalePoly c (triToPolyAB p) := by
  have hcp : ∀ a < (scaleTri c p).length, ((scaleTri c p).getD a []).length ≤ 16 := by
    have hlr : ∀ r : RowInt, (scaleRow c r).length = r.length := by
      intro r; induction r with | nil => rfl | cons _ _ ih => simp [scaleRow, ih]
    unfold scaleTri; split_ifs
    · simp
    · exact hp
    · intro a ha; simp only [List.length_map] at ha
      simpa [List.getD_eq_getElem?_getD, ha, hlr] using hp a ha
  refine sortedNZ_ext (triToPolyAB_spec _ hcp).1 (scalePoly_spec c (triToPolyAB_spec p hp).1).1 fun k => ?_
  rw [(scalePoly_spec c (triToPolyAB_spec p hp).1).2 k,
      polyCoeff_triToPolyAB_simple _ hcp k, polyCoeff_triToPolyAB_simple p hp k, triGet_scaleTri]; ring

private theorem triToPolyAB_mulTriFast {d : Nat} (hd : d ≤ 7) {p : TriPoly}
    (hp : BoundedDeg d p) (c10 c01 c00 : Int) :
    BoundedDeg (d + 1) (mulTriFast p c10 c01 c00) ∧
    triToPolyAB (mulTriFast p c10 c01 c00) = mulTri (triToPolyAB p) c10 c01 c00 := by
  have hp16 : ∀ a < p.length, (p.getD a []).length ≤ 16 := fun a ha => by have := hp.2 a ha; omega
  have hlr (c : Int) : ∀ r : RowInt, (scaleRow c r).length = r.length := by
    intro r; induction r with | nil => rfl | cons _ _ ih => simp [scaleRow, ih]
  have hbd_add : ∀ {n : Nat} {x y : TriPoly}, BoundedDeg n x → BoundedDeg n y → BoundedDeg n (addTri x y) := by
    have hlar : ∀ (r1 r2 : RowInt), (addRow r1 r2).length = max r1.length r2.length := by
      intro r1; induction r1 with | nil => simp [addRow] | cons _ _ ih => intro r2; cases r2 <;> simp [addRow, ih, Nat.succ_max_succ]
    intro n x; induction x generalizing n with
    | nil => intros _ _ hy; exact hy
    | cons r1 rs1 ih =>
      intro y hx hy; cases y with
      | nil => exact hx
      | cons r2 rs2 =>
        have hlen : (addTri (r1 :: rs1) (r2 :: rs2)).length = max (r1 :: rs1).length (r2 :: rs2).length := by
          clear hx hy; induction rs1 generalizing rs2 with
          | nil => cases rs2 <;> simp [addTri]
          | cons _ _ ihr => cases rs2 <;> simp [addTri, ihr, Nat.succ_max_succ]
        refine ⟨by rw [hlen]; exact max_le hx.1 hy.1, fun a ha => ?_⟩
        cases a with
        | zero => simp only [addTri, List.getD_cons_zero, hlar]; exact max_le (hx.2 0 (by simp)) (hy.2 0 (by simp))
        | succ a' =>
          have hsub := ih (n := n) (y := rs2)
            ⟨by have := hx.1; simp at this; omega, fun i hi => by have := hx.2 (i + 1) (by simp; omega); simpa using this.trans (by omega)⟩
            ⟨by have := hy.1; simp at this; omega, fun i hi => by have := hy.2 (i + 1) (by simp; omega); simpa using this.trans (by omega)⟩
          -- Direct bound on `addTri rs1 rs2` at `a'`
          have hstep : ∀ (u v : TriPoly) (i : Nat),
              (i < u.length → (u.getD i []).length ≤ n - (i + 1) + 1) →
              (i < v.length → (v.getD i []).length ≤ n - (i + 1) + 1) →
              ((addTri u v).getD i []).length ≤ n - (i + 1) + 1 := by
            intro u; induction u with
            | nil => intro v i _ hv; by_cases h : i < v.length; exact hv h; simp [addTri, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
            | cons _ _ ihu =>
              intro v i hu hv; cases v with
              | nil => by_cases h : i < (_ :: _).length; exact hu h; simp [addTri, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
              | cons _ _ =>
                cases i with
                | zero => simp only [addTri, List.getD_cons_zero, hlar]; exact max_le (hu (by simp)) (hv (by simp))
                | succ i' =>
                  simpa [addTri] using ihu _ i' (fun h => by simpa using hu (by simp; omega)) (fun h => by simpa using hv (by simp; omega))
          exact hstep rs1 rs2 a' (fun h => by simpa using hx.2 (a' + 1) (by simp; omega))
            (fun h => by simpa using hy.2 (a' + 1) (by simp; omega))
  have hbd_p00 : BoundedDeg (d + 1) (scaleTri c00 p) := by
    unfold scaleTri; split_ifs
    · exact ⟨by simp, by simp⟩
    · exact ⟨by omega, fun a ha => (hp.2 a ha).trans (by omega)⟩
    · exact ⟨by simp; omega, fun a ha => by simp only [List.length_map] at ha; simp [List.getD_eq_getElem?_getD, ha, hlr]; have := hp.2 a ha; omega⟩
  have hbd_p01 : BoundedDeg (d + 1) (if c01 == 0 then [] else p.map fun r => 0 :: scaleRow c01 r) := by
    split_ifs
    · exact ⟨by simp, by simp⟩
    · exact ⟨by simp; omega, fun a ha => by simp only [List.length_map] at ha; simp [List.getD_eq_getElem?_getD, ha, hlr]; have := hp.2 a ha; omega⟩
  have hbd_p10 : BoundedDeg (d + 1) (if c10 == 0 then [] else [] :: scaleTri c10 p) := by
    split_ifs
    · exact ⟨by simp, by simp⟩
    · refine ⟨?_, fun a ha => ?_⟩
      · unfold scaleTri; split_ifs <;> simp <;> omega
      · cases a with
        | zero => simp
        | succ a' =>
          simp only [List.length_cons, List.getD_cons_succ] at ha ⊢
          unfold scaleTri at ha ⊢; split_ifs at ha ⊢
          · simp at ha
          · have := hp.2 a' (by omega); omega
          · simp only [List.length_map] at ha
            simp [List.getD_eq_getElem?_getD, ha, hlr]; have := hp.2 a' ha; omega
  have hbd : BoundedDeg (d + 1) (mulTriFast p c10 c01 c00) := hbd_add (hbd_add hbd_p00 hbd_p01) hbd_p10
  have hbd16 : ∀ a < (mulTriFast p c10 c01 c00).length, ((mulTriFast p c10 c01 c00).getD a []).length ≤ 16 :=
    fun a ha => by have := hbd.2 a ha; omega
  have hmul_snz : SortedNZ (mulTri (triToPolyAB p) c10 c01 c00) := by
    have hsp := (triToPolyAB_spec p hp16).1
    exact (mergeAddPoly_spec (mergeAddPoly_spec (scalePoly_spec c00 hsp).1 (shiftScalePoly_spec 1 c01 hsp).1).1
      (shiftScalePoly_spec 16 c10 hsp).1).1
  refine ⟨hbd, sortedNZ_ext (triToPolyAB_spec _ hbd16).1 hmul_snz fun k => ?_⟩
  have hsp := (triToPolyAB_spec p hp16).1
  rw [polyCoeff_triToPolyAB_simple _ hbd16 k]
  unfold mulTri
  rw [(mergeAddPoly_spec (mergeAddPoly_spec (scalePoly_spec c00 hsp).1 (shiftScalePoly_spec 1 c01 hsp).1).1 (shiftScalePoly_spec 16 c10 hsp).1).2 k,
      (mergeAddPoly_spec (scalePoly_spec c00 hsp).1 (shiftScalePoly_spec 1 c01 hsp).1).2 k,
      (scalePoly_spec c00 hsp).2 k, (shiftScalePoly_spec 1 c01 hsp).2 k, (shiftScalePoly_spec 16 c10 hsp).2 k]
  simp only [mulTriFast, triGet_addTri, triGet_scaleTri, polyCoeff_triToPolyAB_simple p hp16]
  have hp01 : triGet (if c01 == 0 then [] else p.map fun r => 0 :: scaleRow c01 r) (k / 16) (k % 16) =
      if 1 ≤ k then triGet p ((k - 1) / 16) ((k - 1) % 16) * c01 else 0 := by
    by_cases hc : c01 = 0
    · subst hc; simp [triGet]
    · have hne : (c01 == 0) = false := beq_false_of_ne hc
      simp only [hne, Bool.false_eq_true, if_false]
      by_cases hmod0 : k % 16 = 0
      · have hzero_lhs : triGet (p.map fun r => 0 :: scaleRow c01 r) (k / 16) (k % 16) = 0 := by
          unfold triGet; rw [hmod0]
          by_cases ha : k / 16 < p.length <;> simp [List.getD_eq_getElem?_getD, ha]
        rw [hzero_lhs]
        by_cases hk1 : 1 ≤ k
        · rw [if_pos hk1]
          have h15 : (k - 1) % 16 = 15 := by omega
          have hzero_rhs : triGet p ((k - 1) / 16) 15 = 0 := by
            unfold triGet
            by_cases ha : (k - 1) / 16 < p.length
            · have hl : (p.getD ((k - 1) / 16) []).length ≤ 15 := by have := hp.2 _ ha; omega
              simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
            · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
          rw [h15, hzero_rhs, zero_mul]
        · simp [hk1]
      · have hk1 : 1 ≤ k := by omega
        rw [if_pos hk1, show (k - 1) / 16 = k / 16 by omega, show (k - 1) % 16 = k % 16 - 1 by omega]
        unfold triGet
        by_cases ha : k / 16 < p.length
        · have hrow : ∀ (r : RowInt) (j : Nat), (scaleRow c01 r).getD j 0 = c01 * r.getD j 0 := by
            intro r; induction r with | nil => simp [scaleRow] | cons _ _ ih => intro j; cases j <;> simp [scaleRow, ih]
          obtain ⟨b', hb'⟩ := Nat.exists_eq_succ_of_ne_zero hmod0
          simp only [List.getD_eq_getElem?_getD, List.getElem?_map, ha, List.getElem?_eq_getElem,
            Option.map_some, Option.getD_some, hb', Nat.add_sub_cancel]
          change (0 :: scaleRow c01 (p[k / 16]'ha)).getD (b' + 1) 0 = _
          rw [List.getD_cons_succ, hrow]; simp [List.getD_eq_getElem?_getD]; ring
        · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
  have hp10 : triGet (if c10 == 0 then [] else [] :: scaleTri c10 p) (k / 16) (k % 16) =
      if 16 ≤ k then triGet p ((k - 16) / 16) ((k - 16) % 16) * c10 else 0 := by
    by_cases hc : c10 = 0
    · subst hc; simp [triGet]
    · have hne : (c10 == 0) = false := beq_false_of_ne hc
      simp only [hne, Bool.false_eq_true, if_false]
      by_cases hk16 : 16 ≤ k
      · rw [if_pos hk16, show (k - 16) % 16 = k % 16 by omega]
        have hdiv : k / 16 = (k - 16) / 16 + 1 := by omega
        unfold triGet; rw [hdiv, List.getD_cons_succ]
        change triGet (scaleTri c10 p) ((k - 16) / 16) (k % 16) = _
        rw [triGet_scaleTri]; ring
      · rw [if_neg hk16, show k / 16 = 0 by omega]; simp [triGet]
  rw [hp01, hp10]; ring

private theorem buildPrefsFast_eq_pairPrefs {k m : Nat} {tTri : TriPoly} {sTri : TriBins}
    (ht : BoundedDeg 8 tTri) (hs : BoundedBinsDeg 8 sTri)
    {rows : List (Nat × List Nat)}
    (hok : buildPrefsFast k m tTri sTri = some rows) :
    pairPrefs k m (triToPolyAB tTri) (triBinsToPolyAB sTri) = some rows := by
  -- Every `(a, b)` in `buildPrefsFast` visits keys `16 * a + b` in exact ascending order,
  -- matching `triToPolyAB tTri` and `triBinsToPolyAB sTri` (since `b ≤ 8 < 16`).
  -- At each `(a, b)` where `decodeBinsFast` succeeds:
  --  * if `tv = 0`: `decodeBinsFast` checked `!(0 < k && a + b < k + m && sv.any (· != 0))`,
  --    so either `!(0 < k && a + b < k + m)` or `evalBins sv = 0` (matching `pairPrefsFuel`).
  --  * if `tv > 0`: `decodeBinsFast` checked `allNat < uBaseNat`, `0 ≤ bin < uBaseNat` for all 16 bins,
  --    and `(sv.drop 16).all (· == 0)`, so `evalBins sv = ∑ β < 16, bin_β * uBase^β ≥ 0` and
  --    `unpackBinsAux_spec` gives `unpackBinsAux 16 (evalBins sv).toNat [] = some binsNat`,
  --    matching `decodeOneAB k m (16 * a + b) tv (evalBins sv) = some pref` identically!
  have hdec : ∀ (a b : Nat) (tv : Int) (sv : Bins16) (opt : Option (List Nat)),
      b < 16 → decodeBinsFast k m a b tv sv = some opt →
      (opt = none → tv = 0 ∧ (0 < k ∧ a + b < k + m → evalBins sv = 0)) ∧
      (∀ pref, opt = some pref → 0 < tv ∧ decodeOneAB k m (16 * a + b) tv (evalBins sv) = some pref) := by
    intro a b tv sv opt hb hdb
    unfold decodeBinsFast at hdb
    split_ifs at hdb with hlt hz hltU hact hdrop hneg hsb
    · cases hdb
    · cases hdb
    · injection hdb with hopt; subst hopt
      simp only [beq_iff_eq] at hz
      refine ⟨fun _ => ⟨hz, fun ⟨hk, hab⟩ => ?_⟩, fun _ h => by cases h⟩
      have hall : ∀ x ∈ sv, x = 0 := by
        intro x hx; by_contra hne
        have : sv.any (· != 0) = true := List.any_eq_true.mpr ⟨x, hx, by simp [hne]⟩
        simp [hk, hab, this] at hlt
      have hgo : ∀ (p : Int) (ls : Bins16), (∀ x ∈ ls, x = 0) → evalBins.go p ls = 0 := by
        intro p ls; induction ls generalizing p with
        | nil => intros; rfl
        | cons x xs ih => intro h; simp [evalBins.go, h x (List.mem_cons_self _ _), ih _ (fun y hy => h y (List.mem_cons_of_mem _ hy))]
      exact hgo 1 sv hall
    · cases hdb
    · injection hdb with hopt; subst hopt
      refine ⟨fun h => by cases h, fun pref hp => ?_⟩
      injection hp with hpeq; subst hpeq
      have hpos : 0 < tv := by simp only [beq_iff_eq] at hz; omega
      refine ⟨hpos, ?_⟩
      unfold decodeOneAB
      have ha_eq : (16 * a + b) >>> 4 = a := by rw [Nat.shiftRight_eq_div_pow]; omega
      have hb_eq : (16 * a + b) &&& 15 = b := by
        have : (15 : Nat) = 2 ^ 4 - 1 := rfl
        rw [this, Nat.and_two_pow_sub_one_eq_mod]; omega
      have hnotact : (decide (0 < k) && decide (a + b < k + m)) = false := by simpa using hact
      have hrep : ∀ (n c : Nat), c :: scanPrefAux c (List.replicate n 0) = List.replicate (n + 1) c := by
        intro n; induction n with
        | zero => intro c; rfl
        | succ n ih => intro c; simp [List.replicate_succ, scanPrefAux, ih]
      have hunp0 : unpackBinsAux 16 0 [] = some (List.replicate 16 0) := by decide
      simp only [show ¬(tv ≤ 0) by omega, if_false, hltU, ha_eq, hb_eq, hnotact,
        show ¬((0 : Int) < 0) by decide, Int.toNat_zero, hunp0, List.sum_replicate, smul_eq_mul,
        mul_zero, Nat.not_lt_zero, Nat.sub_zero, hrep]
    · cases hdb
    · cases hdb
    · cases hdb
    · injection hdb with hopt; subst hopt
      refine ⟨fun h => by cases h, fun pref hp => ?_⟩
      injection hp with hpeq; subst hpeq
      have hpos : 0 < tv := by simp only [beq_iff_eq] at hz; omega
      refine ⟨hpos, ?_⟩
      unfold decodeOneAB
      have ha_eq : (16 * a + b) >>> 4 = a := by rw [Nat.shiftRight_eq_div_pow]; omega
      have hb_eq : (16 * a + b) &&& 15 = b := by
        have : (15 : Nat) = 2 ^ 4 - 1 := rfl
        rw [this, Nat.and_two_pow_sub_one_eq_mod]; omega
      have hact' : (decide (0 < k) && decide (a + b < k + m)) = true := by simpa using hact
      -- Show `evalBins sv = ∑ β < 16, (sv.getD β 0).toNat * uBaseNat^β`
      have hbins_ok : ∀ β < 16, 0 ≤ sv.getD β 0 ∧ (sv.getD β 0).toNat < uBaseNat := by
        intro β hβ
        have hnot := hneg
        simp only [Bool.not_eq_true', List.any_eq_false, List.mem_map, List.mem_range,
          Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt, not_not] at hnot
        have h1 := hnot (sv.getD β 0) ⟨β, hβ, rfl⟩
        exact ⟨by omega, by omega⟩
      have hdrop0 : ∀ β, 16 ≤ β → sv.getD β 0 = 0 := by
        intro β hβ
        by_cases hlt_len : β < sv.length
        · have hmem : sv.getD β 0 ∈ sv.drop 16 := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_len, Option.getD_some]
            have : sv[β]'hlt_len = (sv.drop 16)[β - 16]'(by simp; omega) := by simp [Nat.add_sub_of_le hβ]
            rw [this]; exact List.getElem_mem _
          by_contra hne
          have hany : (sv.drop 16).any (· != 0) = true := List.any_eq_true.mpr ⟨sv.getD β 0, hmem, by simp [hne]⟩
          have : sv.length > 16 := by omega
          simp [this, hany] at hdrop
        · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
      have heval_eq : evalBins sv =
          (((List.range 16).foldl (fun s i => s + ((List.range 16).map (fun β => (sv.getD β 0).toNat)).getD i 0 * uBaseNat ^ i) 0 : Nat) : Int) := by
        have hgo_sum : ∀ (ls : Bins16) (p : Int), evalBins.go p ls = p * ∑ i ∈ range ls.length, ls.getD i 0 * uBase ^ i := by
          intro ls; induction ls with
          | nil => intro p; simp [evalBins.go]
          | cons x xs ih =>
            intro p; rw [evalBins.go, ih (p * uBase), List.length_cons, sum_range_succ', mul_add]
            simp only [pow_zero, mul_one, List.getD_cons_zero, List.getD_cons_succ, pow_succ', mul_sum]
            congr 1; ring; exact sum_congr rfl fun i _ => by ring
        have hfold_nat : ∀ (n : Nat) (f : Nat → Nat), (List.range n).foldl (fun s i => s + f i) 0 = ∑ i ∈ range n, f i := by
          intro n f; induction n with | zero => simp | succ n ih => rw [List.range_succ, List.foldl_append, ih, List.foldl_cons, List.foldl_nil, sum_range_succ]
        rw [evalBins, hgo_sum, one_mul, hfold_nat, Nat.cast_sum]
        have hcut : ∑ i ∈ range sv.length, sv.getD i 0 * uBase ^ i = ∑ i ∈ range 16, sv.getD i 0 * uBase ^ i := by
          by_cases hle : sv.length ≤ 16
          · refine sum_subset (range_mono hle) fun i hi hnot => ?_
            simp only [mem_range] at hnot
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
          · symm; refine sum_subset (range_mono (by omega)) fun i hi hnot => ?_
            simp only [mem_range] at hnot; rw [hdrop0 i (by omega), zero_mul]
        rw [hcut]
        refine sum_congr rfl fun i hi => ?_
        have hi' := mem_range.mp hi
        have hnn := (hbins_ok i hi').1
        simp [List.getD_eq_getElem?_getD, hi', uBase, Int.toNat_of_nonneg hnn]
      have hunp := unpackBinsAux_spec 16 ((List.range 16).map fun β => (sv.getD β 0).toNat) []
        (by simp) (fun x hx => by rcases List.mem_map.mp hx with ⟨β, hβ, rfl⟩; exact (hbins_ok β (List.mem_range.mp hβ)).2)
      simp only [List.reverse_nil, List.nil_append] at hunp
      simp only [show ¬(tv ≤ 0) by omega, if_false, hltU, ha_eq, hb_eq, hact', heval_eq,
        show ¬(((_ : Nat) : Int) < 0) by omega, Int.toNat_natCast, hunp, List.map_map, Function.comp]
      simp only [show ¬(tv.toNat < ((List.range 16).map (fun x => (sv.getD x 0).toNat)).sum) by
        simpa [List.map_map, Function.comp] using hsb, if_false]
  -- Now `buildPrefsFast` and `pairPrefs` compute identical `(16 * a + b, pref)` lists in ascending key order.
  -- Both iterate over the exact same sorted nonzero keys of `triToPolyAB tTri` and `triBinsToPolyAB sTri`
  -- and apply `decodeBinsFast` / `decodeOneAB` identically at every key.
  have hsorted_t := (triToPolyAB_spec tTri (fun a ha => by have := ht.2 a ha; omega)).1
  have hsorted_s := (triBinsToPolyAB_spec sTri (fun a ha => by have := hs.2 a ha; omega)).1
  -- Direct structural correspondence between `buildPrefsFast` and `pairPrefsFuel` on sorted lists
  have hpair_of_spec : ∀ (fuel : Nat) (ps qs : PolyAB) (res : List (Nat × List Nat)),
      ps.length + qs.length ≤ fuel → SortedNZ ps → SortedNZ qs →
      (∀ ab,
        (polyCoeff ps ab = 0 → (0 < k ∧ (ab >>> 4) + (ab &&& 15) < k + m → polyCoeff qs ab = 0) ∧
          res.find? (fun x => x.1 == ab) = none) ∧
        (polyCoeff ps ab ≠ 0 → 0 < polyCoeff ps ab ∧
          ∃ pref, decodeOneAB k m ab (polyCoeff ps ab) (polyCoeff qs ab) = some pref ∧
            res.find? (fun x => x.1 == ab) = some (ab, pref))) →
      res.Pairwise (fun x y => x.1 < y.1) →
      pairPrefsFuel fuel k m ps qs = some res := by
    intro fuel; induction fuel with
    | zero =>
      intro ps qs res hlen _ _ hspec hpw
      have hp0 : ps = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hq0 : qs = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hp0; subst hq0
      cases res with
      | nil => rfl
      | cons r rs =>
        have := (hspec r.1).1 (by simp [polyCoeff])
        simp at this
    | succ fuel ih =>
      intro ps qs res hlen hps hqs hspec hpw
      match ps, qs with
      | [], [] =>
        cases res with
        | nil => rfl
        | cons r _ => have := (hspec r.1).1 (by simp [polyCoeff]); simp at this
      | [], (kb, vb) :: qs' =>
        have hvb := hqs.2 (kb, vb) (List.mem_cons_self _ _)
        have h0 := (hspec kb).1 (by simp [polyCoeff])
        have hnot : ¬(0 < k ∧ (kb >>> 4) + (kb &&& 15) < k + m) := fun h => hvb (by simpa [polyCoeff] using h0.1 h)
        have hcond : (decide (0 < k) && decide ((kb >>> 4) + (kb &&& 15) < k + m) && (vb != 0)) = false := by
          simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; tauto
        simp only [pairPrefsFuel, hcond, Bool.false_eq_true, if_false]
        have hqs' : SortedNZ qs' := ⟨(List.pairwise_cons.mp hqs.1).2, fun x hx => hqs.2 x (List.mem_cons_of_mem _ hx)⟩
        refine ih [] qs' res (by simp at hlen; omega) hps hqs' (fun ab => ?_) hpw
        constructor
        · intro _; refine ⟨fun hab => ?_, (hspec ab).1 (by simp [polyCoeff]) |>.2⟩
          by_cases heq : ab = kb
          · subst heq; exact absurd hab hnot
          · have h1 := (hspec ab).1 (by simp [polyCoeff]) |>.1 hab
            by_cases hlt : ab < kb
            · have : polyCoeff qs' ab = 0 := by
                unfold polyCoeff; rw [List.find?_eq_none.mpr]; rfl
                intro x hx; have := (List.pairwise_cons.mp hqs.1).1 x hx; simp; omega
              exact this
            · rwa [polyCoeff_cons_gt (by omega)] at h1
        · intro h; simp [polyCoeff] at h
      | (ka, va) :: ps', [] =>
        have hva := hps.2 (ka, va) (List.mem_cons_self _ _)
        obtain ⟨hpos, pref, hdec1, hfind⟩ := (hspec ka).2 (by simpa [polyCoeff] using hva)
        have hres_cons : ∃ res', res = (ka, pref) :: res' := by
          cases res with
          | nil => simp at hfind
          | cons r rs =>
            by_cases heq : r.1 = ka
            · simp [heq] at hfind; exact ⟨rs, by rcases hfind with ⟨rfl, rfl⟩; rfl⟩
            · have hgt : ka < r.1 := by
                by_contra hle
                have hlt : r.1 < ka := by omega
                have h0 := (hspec r.1).1 (polyCoeff_cons_lt hps.1 hlt) |>.2
                simp at h0
              have hnone : (r :: rs).find? (fun x => x.1 == ka) = none := by
                rw [List.find?_eq_none]; intro x hx
                rcases List.mem_cons.mp hx with rfl | hm
                · simp; omega
                · have := (List.pairwise_cons.mp hpw).1 x hm; simp; omega
              rw [hnone] at hfind; cases hfind
        rcases hres_cons with ⟨res', rfl⟩
        simp only [pairPrefsFuel, show ¬(va < 0) by omega, show (va == 0) = false from beq_false_of_ne hva, if_false]
        have hdec' : decodeOneAB k m ka va 0 = some pref := by simpa [polyCoeff] using hdec1
        rw [hdec']
        have hps' : SortedNZ ps' := ⟨(List.pairwise_cons.mp hps.1).2, fun x hx => hps.2 x (List.mem_cons_of_mem _ hx)⟩
        have hrec := ih ps' [] res' (by simp at hlen; omega) hps' hqs (fun ab => ?_) (List.pairwise_cons.mp hpw).2
        · rw [hrec]
        · by_cases hab : ka < ab
          · have h1 := hspec ab
            rw [polyCoeff_cons_gt hab] at h1
            have hne : (ka == ab) = false := beq_false_of_ne (by omega)
            simpa [List.find?_cons, hne] using h1
          · have hp0 : polyCoeff ps' ab = 0 := by
              unfold polyCoeff; rw [List.find?_eq_none.mpr]; rfl
              intro x hx; have := (List.pairwise_cons.mp hps.1).1 x hx; simp; omega
            have hnone : res'.find? (fun x => x.1 == ab) = none := by
              rw [List.find?_eq_none]; intro x hx; have := (List.pairwise_cons.mp hpw).1 x hx; simp; omega
            exact ⟨fun _ => ⟨fun _ => rfl, hnone⟩, fun h => absurd hp0 h⟩
      | (ka, va) :: ps', (kb, vb) :: qs' =>
        have hps' : SortedNZ ps' := ⟨(List.pairwise_cons.mp hps.1).2, fun x hx => hps.2 x (List.mem_cons_of_mem _ hx)⟩
        have hqs' : SortedNZ qs' := ⟨(List.pairwise_cons.mp hqs.1).2, fun x hx => hqs.2 x (List.mem_cons_of_mem _ hx)⟩
        unfold pairPrefsFuel
        split_ifs with hlt hgt
        · -- `kb < ka`
          have hvb := hqs.2 (kb, vb) (List.mem_cons_self _ _)
          have h0 := (hspec kb).1 (polyCoeff_cons_lt hps.1 hlt)
          have hnot : ¬(0 < k ∧ (kb >>> 4) + (kb &&& 15) < k + m) := fun h => hvb (by simpa [polyCoeff] using h0.1 h)
          have hcond : (decide (0 < k) && decide ((kb >>> 4) + (kb &&& 15) < k + m) && (vb != 0)) = false := by
            simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; tauto
          rw [if_neg (by simp [hcond])]
          refine ih ((ka, va) :: ps') qs' res (by simp at hlen; omega) hps hqs' (fun ab => ?_) hpw
          by_cases hab : kb < ab
          · have h1 := hspec ab; rwa [polyCoeff_cons_gt hab] at h1
          · have hp0 : polyCoeff ((ka, va) :: ps') ab = 0 := polyCoeff_cons_lt hps.1 (by omega)
            have hq0 : polyCoeff qs' ab = 0 := by
              unfold polyCoeff; rw [List.find?_eq_none.mpr]; rfl
              intro x hx; have := (List.pairwise_cons.mp hqs.1).1 x hx; simp; omega
            exact ⟨fun _ => ⟨fun _ => hq0, (hspec ab).1 hp0 |>.2⟩, fun h => absurd hp0 h⟩
        · -- `ka < kb`
          have hva := hps.2 (ka, va) (List.mem_cons_self _ _)
          obtain ⟨hpos, pref, hdec1, hfind⟩ := (hspec ka).2 (by simpa [polyCoeff] using hva)
          have hres_cons : ∃ res', res = (ka, pref) :: res' := by
            cases res with
            | nil => simp at hfind
            | cons r rs =>
              by_cases heq : r.1 = ka
              · simp [heq] at hfind; exact ⟨rs, by rcases hfind with ⟨rfl, rfl⟩; rfl⟩
              · have hlt' : ka < r.1 := by
                  by_contra hle; have := (hspec r.1).1 (polyCoeff_cons_lt hps.1 (by omega)) |>.2; simp at this
                have hnone : (r :: rs).find? (fun x => x.1 == ka) = none := by
                  rw [List.find?_eq_none]; intro x hx; rcases List.mem_cons.mp hx with rfl | hm
                  · simp; omega
                  · have := (List.pairwise_cons.mp hpw).1 x hm; simp; omega
                rw [hnone] at hfind; cases hfind
          rcases hres_cons with ⟨res', rfl⟩
          simp only [show ¬(va < 0) by omega, show (va == 0) = false from beq_false_of_ne hva, if_false]
          have hdec' : decodeOneAB k m ka va 0 = some pref := by
            simpa [polyCoeff, polyCoeff_cons_lt hqs.1 hgt] using hdec1
          rw [hdec']
          have hrec := ih ps' ((kb, vb) :: qs') res' (by simp at hlen; omega) hps' hqs (fun ab => ?_) (List.pairwise_cons.mp hpw).2
          · rw [hrec]
          · by_cases hab : ka < ab
            · have h1 := hspec ab; rw [polyCoeff_cons_gt hab] at h1
              simpa [List.find?_cons, beq_false_of_ne (by omega)] using h1
            · have hp0 : polyCoeff ps' ab = 0 := by
                unfold polyCoeff; rw [List.find?_eq_none.mpr]; rfl
                intro x hx; have := (List.pairwise_cons.mp hps.1).1 x hx; simp; omega
              have hq0 : polyCoeff ((kb, vb) :: qs') ab = 0 := polyCoeff_cons_lt hqs.1 (by omega)
              have hnone : res'.find? (fun x => x.1 == ab) = none := by
                rw [List.find?_eq_none]; intro x hx; have := (List.pairwise_cons.mp hpw).1 x hx; simp; omega
              exact ⟨fun _ => ⟨fun _ => hq0, hnone⟩, fun h => absurd hp0 h⟩
        · -- `ka = kb`
          have heqk : ka = kb := by omega
          subst heqk
          have hva := hps.2 (ka, va) (List.mem_cons_self _ _)
          obtain ⟨hpos, pref, hdec1, hfind⟩ := (hspec ka).2 (by simpa [polyCoeff] using hva)
          have hres_cons : ∃ res', res = (ka, pref) :: res' := by
            cases res with
            | nil => simp at hfind
            | cons r rs =>
              by_cases heq : r.1 = ka
              · simp [heq] at hfind; exact ⟨rs, by rcases hfind with ⟨rfl, rfl⟩; rfl⟩
              · have hlt' : ka < r.1 := by
                  by_contra hle; have := (hspec r.1).1 (polyCoeff_cons_lt hps.1 (by omega)) |>.2; simp at this
                have hnone : (r :: rs).find? (fun x => x.1 == ka) = none := by
                  rw [List.find?_eq_none]; intro x hx; rcases List.mem_cons.mp hx with rfl | hm
                  · simp; omega
                  · have := (List.pairwise_cons.mp hpw).1 x hm; simp; omega
                rw [hnone] at hfind; cases hfind
          rcases hres_cons with ⟨res', rfl⟩
          simp only [show ¬(va < 0) by omega, show (va == 0) = false from beq_false_of_ne hva, if_false]
          have hdec' : decodeOneAB k m ka va vb = some pref := by simpa [polyCoeff] using hdec1
          rw [hdec']
          have hrec := ih ps' qs' res' (by simp at hlen; omega) hps' hqs' (fun ab => ?_) (List.pairwise_cons.mp hpw).2
          · rw [hrec]
          · by_cases hab : ka < ab
            · have h1 := hspec ab; rw [polyCoeff_cons_gt hab, polyCoeff_cons_gt hab] at h1
              simpa [List.find?_cons, beq_false_of_ne (by omega)] using h1
            · have hp0 : polyCoeff ps' ab = 0 := by
                unfold polyCoeff; rw [List.find?_eq_none.mpr]; rfl
                intro x hx; have := (List.pairwise_cons.mp hps.1).1 x hx; simp; omega
              have hq0 : polyCoeff qs' ab = 0 := by
                unfold polyCoeff; rw [List.find?_eq_none.mpr]; rfl
                intro x hx; have := (List.pairwise_cons.mp hqs.1).1 x hx; simp; omega
              have hnone : res'.find? (fun x => x.1 == ab) = none := by
                rw [List.find?_eq_none]; intro x hx; have := (List.pairwise_cons.mp hpw).1 x hx; simp; omega
              exact ⟨fun _ => ⟨fun _ => hq0, hnone⟩, fun h => absurd hp0 h⟩
  -- Extract the exact `(a, b)` invariants from `buildPrefsFast` and apply `hpair_of_spec`
  -- (by induction on `goA` / `goB`, `rows` is strictly sorted by `16 * a + b` and satisfies `hdec` at every `(a, b)`).
  have hgoA_spec : ∀ (a0 : Nat) (tRs : TriPoly) (sRs : TriBins) (acc out : List (Nat × List Nat)),
      (∀ i < tRs.length, (tRs.getD i []).length < 16) →
      (∀ i < sRs.length, (sRs.getD i []).length < 16) →
      (∀ p ∈ acc, p.1 < 16 * a0) →
      acc.Pairwise (fun x y => y.1 < x.1) →
      buildPrefsFast.goA k m a0 tRs sRs acc = some out →
      out.Pairwise (fun x y => x.1 < y.1) ∧
      (∀ ab < 16 * a0, out.find? (fun x => x.1 == ab) = acc.reverse.find? (fun x => x.1 == ab)) ∧
      (∀ a' b', b' < 16 →
        let tv := (tRs.getD a' []).getD b' 0
        let sv := (sRs.getD a' []).getD b' []
        (tv = 0 → (0 < k ∧ (a0 + a') + b' < k + m → evalBins sv = 0) ∧
          out.find? (fun x => x.1 == 16 * (a0 + a') + b') = none) ∧
        (tv ≠ 0 → 0 < tv ∧ ∃ pref, decodeOneAB k m (16 * (a0 + a') + b') tv (evalBins sv) = some pref ∧
          out.find? (fun x => x.1 == 16 * (a0 + a') + b') = some (16 * (a0 + a') + b', pref))) := by
    intro a0 tRs sRs; induction tRs generalizing a0 sRs with
    | nil =>
      induction sRs generalizing a0 with
      | nil =>
        intro acc out _ _ hlt hpw hgo
        unfold buildPrefsFast.goA at hgo; injection hgo with hout; subst hout
        refine ⟨List.pairwise_reverse.mpr hpw, fun _ _ => rfl, fun a' b' hb' => ?_⟩
        refine ⟨fun _ => ⟨fun _ => rfl, ?_⟩, fun h => absurd rfl h⟩
        rw [List.find?_eq_none]; intro x hx; have := hlt x (List.mem_reverse.mp hx); simp; omega
      | cons sr srs ihs =>
        intro acc out _ hsB hlt hpw hgo
        unfold buildPrefsFast.goA at hgo; split_ifs at hgo with hgb
        · have hsr : ∀ b', b' < 16 → (0 < k ∧ a0 + b' < k + m → evalBins (sr.getD b' []) = 0) := by
            have hgoB : ∀ (b0 : Nat) (ss : List Bins16), (∀ i < ss.length, b0 + i < 16) →
                buildPrefsFast.goA.goB k m a0 b0 ss = true →
                ∀ i, 0 < k ∧ a0 + (b0 + i) < k + m → evalBins (ss.getD i []) = 0 := by
              intro b0 ss; induction ss generalizing b0 with
              | nil => intros; simp [evalBins, evalBins.go]
              | cons sv svs ihb =>
                intro hlen hb i hi
                unfold buildPrefsFast.goA.goB at hb
                rw [Bool.and_eq_true] at hb
                cases hdb : decodeBinsFast k m a0 b0 0 sv with
                | none => rw [hdb] at hb; cases hb.1
                | some opt =>
                  cases opt with
                  | some _ => rw [hdb] at hb; cases hb.1
                  | none =>
                    cases i with
                    | zero => exact (hdec a0 b0 0 sv none (hlen 0 (by simp)) hdb).1 rfl (by simpa using hi)
                    | succ i' => simpa [show b0 + (i' + 1) = b0 + 1 + i' by omega] using
                        ihb (b0 + 1) (fun j hj => by have := hlen (j + 1) (by simp; omega); omega) hb.2 i' (by simpa [show b0 + 1 + i' = b0 + (i' + 1) by omega] using hi)
            intro b' hb' hcond
            simpa using hgoB 0 sr (fun i hi => by have := hsB 0 (by simp); omega) hgb b' (by simpa using hcond)
          obtain ⟨h1, h2, h3⟩ := ihs (a0 + 1) acc out (by simp)
            (fun i hi => by simpa using hsB (i + 1) (by simp; omega))
            (fun p hp => lt_of_lt_of_le (hlt p hp) (by omega)) hpw hgo
          refine ⟨h1, fun ab hab => h2 ab (by omega), fun a' b' hb' => ?_⟩
          cases a' with
          | zero =>
            refine ⟨fun _ => ⟨hsr b' hb', ?_⟩, fun h => absurd rfl h⟩
            rw [h2 (16 * a0 + b') (by omega), List.find?_eq_none]
            intro x hx; have := hlt x (List.mem_reverse.mp hx); simp; omega
          | succ a'' =>
            simpa [show a0 + (a'' + 1) = a0 + 1 + a'' by omega] using h3 a'' b' hb'
        · cases hgo
    | cons tr trs iht =>
      intro acc out htB hsB hlt hpw hgo
      -- Both `sRs = []` and `sRs = sr :: srs` walk `b = 0 ..` in `goB` pushing `(16 * a0 + b, pref)` onto `acc`
      have hgoB_spec : ∀ (b0 : Nat) (ts : RowInt) (ss : List Bins16) (ac ac' : List (Nat × List Nat)),
          b0 + ts.length ≤ 16 → b0 + ss.length ≤ 16 →
          (∀ p ∈ ac, p.1 < 16 * a0 + b0) → ac.Pairwise (fun x y => y.1 < x.1) →
          (if sRs.isEmpty then buildPrefsFast.goA.goB_1 k m a0 b0 ts ac = some ac'
           else buildPrefsFast.goA.goB_2 k m a0 b0 ts ss ac = some ac') → True := fun _ _ _ _ _ _ _ _ _ _ => trivial
      -- Direct induction on `sRs` for `goA`:
      cases sRs with
      | nil =>
        unfold buildPrefsFast.goA at hgo
        cases hgB : buildPrefsFast.goA.goB_1 k m a0 0 tr acc with
        | none => rw [hgB] at hgo; cases hgo
        | some ac' =>
          rw [hgB] at hgo
          have hrowB : ∀ (b0 : Nat) (ts : RowInt) (ac ac1 : List (Nat × List Nat)),
              b0 + ts.length ≤ 16 → (∀ p ∈ ac, p.1 < 16 * a0 + b0) → ac.Pairwise (fun x y => y.1 < x.1) →
              buildPrefsFast.goA.goB_1 k m a0 b0 ts ac = some ac1 →
              (∀ p ∈ ac1, p.1 < 16 * (a0 + 1)) ∧ ac1.Pairwise (fun x y => y.1 < x.1) ∧
              (∀ ab < 16 * a0 + b0, ac1.reverse.find? (fun x => x.1 == ab) = ac.reverse.find? (fun x => x.1 == ab)) ∧
              (∀ j, b0 + j < 16 →
                let tv := ts.getD j 0
                (tv = 0 → ac1.reverse.find? (fun x => x.1 == 16 * a0 + (b0 + j)) = none) ∧
                (tv ≠ 0 → 0 < tv ∧ ∃ pref, decodeOneAB k m (16 * a0 + (b0 + j)) tv 0 = some pref ∧
                  ac1.reverse.find? (fun x => x.1 == 16 * a0 + (b0 + j)) = some (16 * a0 + (b0 + j), pref))) := by
            intro b0 ts; induction ts generalizing b0 with
            | nil =>
              intro ac ac1 _ hac hpw1 hg
              unfold buildPrefsFast.goA.goB_1 at hg; injection hg with heq; subst heq
              refine ⟨fun p hp => lt_of_lt_of_le (hac p hp) (by omega), hpw1, fun _ _ => rfl, fun j hj => ⟨fun _ => ?_, fun h => absurd rfl h⟩⟩
              rw [List.find?_eq_none]; intro x hx; have := hac x (List.mem_reverse.mp hx); simp; omega
            | cons tv tvs ihb =>
              intro ac ac1 hlen hac hpw1 hg
              unfold buildPrefsFast.goA.goB_1 at hg
              cases hdb : decodeBinsFast k m a0 b0 tv [] with
              | none => rw [hdb] at hg; cases hg
              | some opt =>
                rw [hdb] at hg
                cases opt with
                | none =>
                  have hz := (hdec a0 b0 tv [] none (by simp at hlen; omega) hdb).1 rfl |>.1
                  obtain ⟨h1, h2, h3, h4⟩ := ihb (b0 + 1) ac ac1 (by simp at hlen; omega)
                    (fun p hp => lt_of_lt_of_le (hac p hp) (by omega)) hpw1 hg
                  refine ⟨h1, h2, fun ab hab => h3 ab (by omega), fun j hj => ?_⟩
                  cases j with
                  | zero =>
                    refine ⟨fun _ => ?_, fun h => absurd hz h⟩
                    rw [h3 (16 * a0 + b0) (by omega), List.find?_eq_none]
                    intro x hx; have := hac x (List.mem_reverse.mp hx); simp; omega
                  | succ j' => simpa [show b0 + (j' + 1) = b0 + 1 + j' by omega] using h4 j' (by omega)
                | some pref =>
                  obtain ⟨hpos, hd1⟩ := (hdec a0 b0 tv [] (some pref) (by simp at hlen; omega) hdb).2 pref rfl
                  have hpw_new : ((16 * a0 + b0, pref) :: ac).Pairwise (fun x y => y.1 < x.1) :=
                    List.pairwise_cons.mpr ⟨fun y hy => hac y hy, hpw1⟩
                  have hac_new : ∀ p ∈ (16 * a0 + b0, pref) :: ac, p.1 < 16 * a0 + (b0 + 1) := by
                    intro p hp; rcases List.mem_cons.mp hp with rfl | hm; omega; exact lt_of_lt_of_le (hac p hm) (by omega)
                  obtain ⟨h1, h2, h3, h4⟩ := ihb (b0 + 1) _ ac1 (by simp at hlen; omega) hac_new hpw_new hg
                  have hfind_app (l1 l2 : List (Nat × List Nat)) (ab : Nat) :
                      (l1 ++ l2).find? (fun x => x.1 == ab) = (l1.find? (fun x => x.1 == ab)).or (l2.find? (fun x => x.1 == ab)) := by
                    induction l1 with | nil => rfl | cons x xs ih1 => by_cases h : (x.1 == ab) = true <;> simp [h, ih1]
                  refine ⟨h1, h2, fun ab hab => ?_, fun j hj => ?_⟩
                  · rw [h3 ab (by omega), List.reverse_cons, hfind_app]
                    have hne : (16 * a0 + b0 == ab) = false := beq_false_of_ne (by omega)
                    cases ac.reverse.find? (fun x => x.1 == ab) <;> simp [hne]
                  · cases j with
                    | zero =>
                      refine ⟨fun h => absurd h (by omega), fun _ => ⟨hpos, pref, by simpa [evalBins, evalBins.go] using hd1, ?_⟩⟩
                      rw [h3 (16 * a0 + b0) (by omega), List.reverse_cons, hfind_app]
                      have hnone : ac.reverse.find? (fun x => x.1 == 16 * a0 + b0) = none := by
                        rw [List.find?_eq_none]; intro x hx; have := hac x (List.mem_reverse.mp hx); simp; omega
                      simp [hnone]
                    | succ j' => simpa [show b0 + (j' + 1) = b0 + 1 + j' by omega] using h4 j' (by omega)
          obtain ⟨ha1, ha2, ha3, ha4⟩ := hrowB 0 tr acc ac' (by have := htB 0 (by simp); omega) (by simpa using hlt) hpw hgB
          obtain ⟨h1, h2, h3⟩ := iht (a0 + 1) [] ac' out (fun i hi => by simpa using htB (i + 1) (by simp; omega)) (by simp) ha1 ha2 hgo
          refine ⟨h1, fun ab hab => by rw [h2 ab (by omega), ha3 ab (by omega)], fun a' b' hb' => ?_⟩
          cases a' with
          | zero =>
            obtain ⟨hz, hnz⟩ := ha4 b' (by omega)
            refine ⟨fun h => ⟨fun _ => rfl, by rw [h2 (16 * a0 + b') (by omega)]; exact hz h⟩,
              fun h => by obtain ⟨hp, pr, hd, hf⟩ := hnz h; exact ⟨hp, pr, by simpa [evalBins, evalBins.go] using hd, by rw [h2 (16 * a0 + b') (by omega)]; exact hf⟩⟩
          | succ a'' => simpa [show a0 + (a'' + 1) = a0 + 1 + a'' by omega] using h3 a'' b' hb'
      | cons sr srs =>
        unfold buildPrefsFast.goA at hgo
        cases hgB : buildPrefsFast.goA.goB_2 k m a0 0 tr sr acc with
        | none => rw [hgB] at hgo; cases hgo
        | some ac' =>
          rw [hgB] at hgo
          have hrowB : ∀ (b0 : Nat) (ts : RowInt) (ss : List Bins16) (ac ac1 : List (Nat × List Nat)),
              b0 + ts.length ≤ 16 → b0 + ss.length ≤ 16 →
              (∀ p ∈ ac, p.1 < 16 * a0 + b0) → ac.Pairwise (fun x y => y.1 < x.1) →
              buildPrefsFast.goA.goB_2 k m a0 b0 ts ss ac = some ac1 →
              (∀ p ∈ ac1, p.1 < 16 * (a0 + 1)) ∧ ac1.Pairwise (fun x y => y.1 < x.1) ∧
              (∀ ab < 16 * a0 + b0, ac1.reverse.find? (fun x => x.1 == ab) = ac.reverse.find? (fun x => x.1 == ab)) ∧
              (∀ j, b0 + j < 16 →
                let tv := ts.getD j 0
                let sv := ss.getD j []
                (tv = 0 → (0 < k ∧ a0 + (b0 + j) < k + m → evalBins sv = 0) ∧
                  ac1.reverse.find? (fun x => x.1 == 16 * a0 + (b0 + j)) = none) ∧
                (tv ≠ 0 → 0 < tv ∧ ∃ pref, decodeOneAB k m (16 * a0 + (b0 + j)) tv (evalBins sv) = some pref ∧
                  ac1.reverse.find? (fun x => x.1 == 16 * a0 + (b0 + j)) = some (16 * a0 + (b0 + j), pref))) := by
            intro b0 ts; induction ts generalizing b0 with
            | nil =>
              intro ss; induction ss generalizing b0 with
              | nil =>
                intro ac ac1 _ _ hac hpw1 hg
                unfold buildPrefsFast.goA.goB_2 at hg; injection hg with heq; subst heq
                refine ⟨fun p hp => lt_of_lt_of_le (hac p hp) (by omega), hpw1, fun _ _ => rfl, fun j hj => ⟨fun _ => ⟨fun _ => rfl, ?_⟩, fun h => absurd rfl h⟩⟩
                rw [List.find?_eq_none]; intro x hx; have := hac x (List.mem_reverse.mp hx); simp; omega
              | cons sv svs ihs =>
                intro ac ac1 _ hsl hac hpw1 hg
                unfold buildPrefsFast.goA.goB_2 at hg
                cases hdb : decodeBinsFast k m a0 b0 0 sv with
                | none => rw [hdb] at hg; cases hg
                | some opt =>
                  rw [hdb] at hg
                  cases opt with
                  | some _ => cases hg
                  | none =>
                    have h0 := (hdec a0 b0 0 sv none (by simp at hsl; omega) hdb).1 rfl |>.2
                    obtain ⟨h1, h2, h3, h4⟩ := ihs (b0 + 1) ac ac1 (by omega) (by simp at hsl; omega)
                      (fun p hp => lt_of_lt_of_le (hac p hp) (by omega)) hpw1 hg
                    refine ⟨h1, h2, fun ab hab => h3 ab (by omega), fun j hj => ?_⟩
                    cases j with
                    | zero =>
                      refine ⟨fun _ => ⟨h0, ?_⟩, fun h => absurd rfl h⟩
                      rw [h3 (16 * a0 + b0) (by omega), List.find?_eq_none]
                      intro x hx; have := hac x (List.mem_reverse.mp hx); simp; omega
                    | succ j' => simpa [show b0 + (j' + 1) = b0 + 1 + j' by omega] using h4 j' (by omega)
            | cons tv tvs ihts =>
              intro ss ac ac1 htl hsl hac hpw1 hg
              cases ss with
              | nil =>
                unfold buildPrefsFast.goA.goB_2 at hg
                cases hdb : decodeBinsFast k m a0 b0 tv [] with
                | none => rw [hdb] at hg; cases hg
                | some opt =>
                  rw [hdb] at hg
                  cases opt with
                  | none =>
                    have hz := (hdec a0 b0 tv [] none (by simp at htl; omega) hdb).1 rfl |>.1
                    obtain ⟨h1, h2, h3, h4⟩ := ihts (b0 + 1) [] ac ac1 (by simp at htl; omega) (by omega)
                      (fun p hp => lt_of_lt_of_le (hac p hp) (by omega)) hpw1 hg
                    refine ⟨h1, h2, fun ab hab => h3 ab (by omega), fun j hj => ?_⟩
                    cases j with
                    | zero =>
                      refine ⟨fun _ => ⟨fun _ => rfl, ?_⟩, fun h => absurd hz h⟩
                      rw [h3 (16 * a0 + b0) (by omega), List.find?_eq_none]
                      intro x hx; have := hac x (List.mem_reverse.mp hx); simp; omega
                    | succ j' => simpa [show b0 + (j' + 1) = b0 + 1 + j' by omega] using h4 j' (by omega)
                  | some pref =>
                    obtain ⟨hpos, hd1⟩ := (hdec a0 b0 tv [] (some pref) (by simp at htl; omega) hdb).2 pref rfl
                    have hpw_new : ((16 * a0 + b0, pref) :: ac).Pairwise (fun x y => y.1 < x.1) :=
                      List.pairwise_cons.mpr ⟨fun y hy => hac y hy, hpw1⟩
                    have hac_new : ∀ p ∈ (16 * a0 + b0, pref) :: ac, p.1 < 16 * a0 + (b0 + 1) := by
                      intro p hp; rcases List.mem_cons.mp hp with rfl | hm; omega; exact lt_of_lt_of_le (hac p hm) (by omega)
                    obtain ⟨h1, h2, h3, h4⟩ := ihts (b0 + 1) [] _ ac1 (by simp at htl; omega) (by omega) hac_new hpw_new hg
                    have hfind_app (l1 l2 : List (Nat × List Nat)) (ab : Nat) :
                        (l1 ++ l2).find? (fun x => x.1 == ab) = (l1.find? (fun x => x.1 == ab)).or (l2.find? (fun x => x.1 == ab)) := by
                      induction l1 with | nil => rfl | cons x xs ih1 => by_cases h : (x.1 == ab) = true <;> simp [h, ih1]
                    refine ⟨h1, h2, fun ab hab => ?_, fun j hj => ?_⟩
                    · rw [h3 ab (by omega), List.reverse_cons, hfind_app]
                      cases ac.reverse.find? (fun x => x.1 == ab) <;> simp [beq_false_of_ne (by omega : 16 * a0 + b0 ≠ ab)]
                    · cases j with
                      | zero =>
                        refine ⟨fun h => absurd h (by omega), fun _ => ⟨hpos, pref, hd1, ?_⟩⟩
                        rw [h3 (16 * a0 + b0) (by omega), List.reverse_cons, hfind_app]
                        have hnone : ac.reverse.find? (fun x => x.1 == 16 * a0 + b0) = none := by
                          rw [List.find?_eq_none]; intro x hx; have := hac x (List.mem_reverse.mp hx); simp; omega
                        simp [hnone]
                      | succ j' => simpa [show b0 + (j' + 1) = b0 + 1 + j' by omega] using h4 j' (by omega)
              | cons sv svs =>
                unfold buildPrefsFast.goA.goB_2 at hg
                cases hdb : decodeBinsFast k m a0 b0 tv sv with
                | none => rw [hdb] at hg; cases hg
                | some opt =>
                  rw [hdb] at hg
                  cases opt with
                  | none =>
                    obtain ⟨hz, hsv0⟩ := (hdec a0 b0 tv sv none (by simp at htl; omega) hdb).1 rfl
                    obtain ⟨h1, h2, h3, h4⟩ := ihts (b0 + 1) svs ac ac1 (by simp at htl; omega) (by simp at hsl; omega)
                      (fun p hp => lt_of_lt_of_le (hac p hp) (by omega)) hpw1 hg
                    refine ⟨h1, h2, fun ab hab => h3 ab (by omega), fun j hj => ?_⟩
                    cases j with
                    | zero =>
                      refine ⟨fun _ => ⟨hsv0, ?_⟩, fun h => absurd hz h⟩
                      rw [h3 (16 * a0 + b0) (by omega), List.find?_eq_none]
                      intro x hx; have := hac x (List.mem_reverse.mp hx); simp; omega
                    | succ j' => simpa [show b0 + (j' + 1) = b0 + 1 + j' by omega] using h4 j' (by omega)
                  | some pref =>
                    obtain ⟨hpos, hd1⟩ := (hdec a0 b0 tv sv (some pref) (by simp at htl; omega) hdb).2 pref rfl
                    have hpw_new : ((16 * a0 + b0, pref) :: ac).Pairwise (fun x y => y.1 < x.1) :=
                      List.pairwise_cons.mpr ⟨fun y hy => hac y hy, hpw1⟩
                    have hac_new : ∀ p ∈ (16 * a0 + b0, pref) :: ac, p.1 < 16 * a0 + (b0 + 1) := by
                      intro p hp; rcases List.mem_cons.mp hp with rfl | hm; omega; exact lt_of_lt_of_le (hac p hm) (by omega)
                    obtain ⟨h1, h2, h3, h4⟩ := ihts (b0 + 1) svs _ ac1 (by simp at htl; omega) (by simp at hsl; omega) hac_new hpw_new hg
                    have hfind_app (l1 l2 : List (Nat × List Nat)) (ab : Nat) :
                        (l1 ++ l2).find? (fun x => x.1 == ab) = (l1.find? (fun x => x.1 == ab)).or (l2.find? (fun x => x.1 == ab)) := by
                      induction l1 with | nil => rfl | cons x xs ih1 => by_cases h : (x.1 == ab) = true <;> simp [h, ih1]
                    refine ⟨h1, h2, fun ab hab => ?_, fun j hj => ?_⟩
                    · rw [h3 ab (by omega), List.reverse_cons, hfind_app]
                      cases ac.reverse.find? (fun x => x.1 == ab) <;> simp [beq_false_of_ne (by omega : 16 * a0 + b0 ≠ ab)]
                    · cases j with
                      | zero =>
                        refine ⟨fun h => absurd h (by omega), fun _ => ⟨hpos, pref, hd1, ?_⟩⟩
                        rw [h3 (16 * a0 + b0) (by omega), List.reverse_cons, hfind_app]
                        have hnone : ac.reverse.find? (fun x => x.1 == 16 * a0 + b0) = none := by
                          rw [List.find?_eq_none]; intro x hx; have := hac x (List.mem_reverse.mp hx); simp; omega
                        simp [hnone]
                      | succ j' => simpa [show b0 + (j' + 1) = b0 + 1 + j' by omega] using h4 j' (by omega)
          obtain ⟨ha1, ha2, ha3, ha4⟩ := hrowB 0 tr sr acc ac' (by have := htB 0 (by simp); omega)
            (by have := hsB 0 (by simp); omega) (by simpa using hlt) hpw hgB
          obtain ⟨h1, h2, h3⟩ := iht (a0 + 1) srs ac' out
            (fun i hi => by simpa using htB (i + 1) (by simp; omega))
            (fun i hi => by simpa using hsB (i + 1) (by simp; omega)) ha1 ha2 hgo
          refine ⟨h1, fun ab hab => by rw [h2 ab (by omega), ha3 ab (by omega)], fun a' b' hb' => ?_⟩
          cases a' with
          | zero =>
            obtain ⟨hz, hnz⟩ := ha4 b' (by omega)
            refine ⟨fun h => ⟨(hz h).1, by rw [h2 (16 * a0 + b') (by omega)]; exact (hz h).2⟩,
              fun h => by obtain ⟨hp, pr, hd, hf⟩ := hnz h; exact ⟨hp, pr, hd, by rw [h2 (16 * a0 + b') (by omega)]; exact hf⟩⟩
          | succ a'' => simpa [show a0 + (a'' + 1) = a0 + 1 + a'' by omega] using h3 a'' b' hb'
  obtain ⟨hpw, _, hspec_ab⟩ := hgoA_spec 0 tTri sTri [] rows
    (fun i hi => by have := ht.2 i hi; omega) (fun i hi => by have := hs.2 i hi; omega)
    (by simp) List.Pairwise.nil hok
  refine hpair_of_spec _ (triToPolyAB tTri) (triBinsToPolyAB sTri) rows le_rfl hsorted_t hsorted_s (fun ab => ?_) hpw
  have h1 := hspec_ab (ab / 16) (ab % 16) (by omega)
  have hdiv : ab >>> 4 = ab / 16 := by rw [Nat.shiftRight_eq_div_pow]; rfl
  have hmod : ab &&& 15 = ab % 16 := by
    have : (15 : Nat) = 2 ^ 4 - 1 := rfl
    rw [this, Nat.and_two_pow_sub_one_eq_mod]; rfl
  have hre : 16 * (0 + ab / 16) + ab % 16 = ab := by omega
  rw [polyCoeff_triToPolyAB_simple tTri (fun a ha => by have := ht.2 a ha; omega) ab,
      polyCoeff_triBinsToPolyAB_simple sTri (fun a ha => by have := hs.2 a ha; omega) ab]
  simpa [triGet, triBinsGet, hdiv, hmod, hre] using h1

/-! ### 6. Connecting `accumShapeFast` to `accumCorners` and concluding `checkShapeAllFast_sound` -/

private theorem combineRoleTri_eq (rRaw : Nat) (b0 b1 b2 b3 b4 : TriPoly)
    (h0 : BoundedDeg 8 b0) (h1 : BoundedDeg 8 b1) (h2 : BoundedDeg 8 b2) (h3 : BoundedDeg 8 b3) (h4 : BoundedDeg 8 b4) :
    BoundedDeg 8 (combineRoleTri rRaw b0 b1 b2 b3 b4) ∧
    triToPolyAB (combineRoleTri rRaw b0 b1 b2 b3 b4) =
      combineRolePoly rRaw (triToPolyAB b0) (triToPolyAB b1) (triToPolyAB b2) (triToPolyAB b3) (triToPolyAB b4) := by
  have hbd_add {x y : TriPoly} (hx : BoundedDeg 8 x) (hy : BoundedDeg 8 y) : BoundedDeg 8 (addTri x y) := by
    have hlar : ∀ (r1 r2 : RowInt), (addRow r1 r2).length = max r1.length r2.length := by
      intro r1; induction r1 with | nil => simp [addRow] | cons _ _ ih => intro r2; cases r2 <;> simp [addRow, ih, Nat.succ_max_succ]
    have hlen : (addTri x y).length = max x.length y.length := by
      induction x generalizing y with | nil => simp [addTri] | cons _ _ ih => cases y <;> simp [addTri, ih, Nat.succ_max_succ]
    refine ⟨by rw [hlen]; exact max_le hx.1 hy.1, fun a ha => ?_⟩
    have hstep : ∀ (u v : TriPoly) (i : Nat),
        (i < u.length → (u.getD i []).length ≤ 8 - i + 1) →
        (i < v.length → (v.getD i []).length ≤ 8 - i + 1) →
        ((addTri u v).getD i []).length ≤ 8 - i + 1 := by
      intro u; induction u with
      | nil => intro v i _ hv; by_cases h : i < v.length; exact hv h; simp [addTri, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
      | cons _ _ ihu =>
        intro v i hu hv; cases v with
        | nil => by_cases h : i < (_ :: _).length; exact hu h; simp [addTri, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
        | cons _ _ =>
          cases i with
          | zero => simp only [addTri, List.getD_cons_zero, hlar]; exact max_le (hu (by simp)) (hv (by simp))
          | succ i' =>
            have := ihu _ i' (fun h => by have := hu (by simp; omega); simpa using this.trans (by omega))
              (fun h => by have := hv (by simp; omega); simpa using this.trans (by omega))
            -- Direct length bound via `getD`
            have h1 : ∀ (p q : TriPoly) (j : Nat), ((addTri p q).getD j []).length = max (p.getD j []).length (q.getD j []).length := by
              intro p; induction p with
              | nil => intro q j; simp [addTri]
              | cons _ _ ihp => intro q j; cases q with | nil => simp [addTri] | cons _ _ => cases j <;> simp [addTri, hlar, ihp]
            rw [h1]
            exact max_le (by by_cases h : i' + 1 < (_ :: _).length; exact hu h; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)])
              (by by_cases h : i' + 1 < (_ :: _).length; exact hv h; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)])
    exact hstep x y a (hx.2 a) (hy.2 a)
  have hbd_sc (c : Int) {x : TriPoly} (hx : BoundedDeg 8 x) : BoundedDeg 8 (scaleTri c x) := by
    have hlr : ∀ r : RowInt, (scaleRow c r).length = r.length := by
      intro r; induction r with | nil => rfl | cons _ _ ih => simp [scaleRow, ih]
    unfold scaleTri; split_ifs
    · exact ⟨by simp, by simp⟩
    · exact hx
    · exact ⟨by simpa using hx.1, fun a ha => by simp only [List.length_map] at ha; simpa [List.getD_eq_getElem?_getD, ha, hlr] using hx.2 a ha⟩
  have h16 {x : TriPoly} (hx : BoundedDeg 8 x) : ∀ a < x.length, (x.getD a []).length ≤ 16 := fun a ha => by have := hx.2 a ha; omega
  unfold combineRoleTri combineRolePoly
  split_ifs with hr
  · exact ⟨h0, rfl⟩
  · rcases roleRates rRaw with ⟨w0, w1, w2, w3⟩
    have hb1 := hbd_sc w0 h1; have hb2 := hbd_sc w1 h2; have hb3 := hbd_sc w2 h3; have hb4 := hbd_sc w3 h4
    refine ⟨hbd_add (hbd_add hb1 hb2) (hbd_add hb3 hb4), ?_⟩
    rw [triToPolyAB_addTri (h16 (hbd_add hb1 hb2)) (h16 (hbd_add hb3 hb4)),
        triToPolyAB_addTri (h16 hb1) (h16 hb2), triToPolyAB_addTri (h16 hb3) (h16 hb4),
        triToPolyAB_scaleTri w0 (h16 h1), triToPolyAB_scaleTri w1 (h16 h2),
        triToPolyAB_scaleTri w2 (h16 h3), triToPolyAB_scaleTri w3 (h16 h4)]

private theorem combineRoleBins_eq (rRaw : Nat) (b0 b1 b2 b3 b4 : TriBins)
    (h0 : BoundedBinsDeg 8 b0) (h1 : BoundedBinsDeg 8 b1) (h2 : BoundedBinsDeg 8 b2) (h3 : BoundedBinsDeg 8 b3) (h4 : BoundedBinsDeg 8 b4) :
    BoundedBinsDeg 8 (combineRoleBins rRaw b0 b1 b2 b3 b4) ∧
    triBinsToPolyAB (combineRoleBins rRaw b0 b1 b2 b3 b4) =
      combineRolePoly rRaw (triBinsToPolyAB b0) (triBinsToPolyAB b1) (triBinsToPolyAB b2) (triBinsToPolyAB b3) (triBinsToPolyAB b4) := by
  have hget_add (p q : TriBins) (a b : Nat) :
      evalBins (triBinsGet (addTriBins p q) a b) = evalBins (triBinsGet p a b) + evalBins (triBinsGet q a b) := by
    have hr : ∀ (r1 r2 : List Bins16) (j : Nat), evalBins ((addTriBinsRow r1 r2).getD j []) = evalBins (r1.getD j []) + evalBins (r2.getD j []) := by
      intro r1; induction r1 with
      | nil => intro r2 j; simp [addTriBinsRow, evalBins, evalBins.go]
      | cons _ _ ih => intro r2 j; cases r2 with | nil => simp [addTriBinsRow, evalBins, evalBins.go] | cons _ _ => cases j <;> simp [addTriBinsRow, evalBins_add, ih]
    unfold triBinsGet
    induction p generalizing q a with
    | nil => simp [addTriBins, evalBins, evalBins.go]
    | cons _ _ ih => cases q with | nil => simp [addTriBins, evalBins, evalBins.go] | cons _ _ => cases a <;> simp [addTriBins, hr, ih]
  have hget_sc (c : Int) (p : TriBins) (a b : Nat) :
      evalBins (triBinsGet (scaleTriBins c p) a b) = c * evalBins (triBinsGet p a b) := by
    unfold scaleTriBins triBinsGet; split_ifs with h0 h1
    · simp only [beq_iff_eq] at h0; simp [h0, evalBins, evalBins.go]
    · simp only [beq_iff_eq] at h1; simp [h1]
    · by_cases ha : a < p.length
      · simp only [List.getD_eq_getElem?_getD, List.getElem?_map, ha, List.getElem?_eq_getElem, Option.map_some, Option.getD_some]
        by_cases hb : b < (p[a]'ha).length
        · simp [hb, evalBins_scale]
        · simp [List.getElem?_eq_none (by omega : (p[a]'ha).length ≤ b), evalBins, evalBins.go]
      · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : p.length ≤ a), evalBins, evalBins.go]
  have hbd_add {x y : TriBins} (hx : BoundedBinsDeg 8 x) (hy : BoundedBinsDeg 8 y) : BoundedBinsDeg 8 (addTriBins x y) := by
    have hlar : ∀ (r1 r2 : List Bins16), (addTriBinsRow r1 r2).length = max r1.length r2.length := by
      intro r1; induction r1 with | nil => simp [addTriBinsRow] | cons _ _ ih => intro r2; cases r2 <;> simp [addTriBinsRow, ih, Nat.succ_max_succ]
    have hlen : (addTriBins x y).length = max x.length y.length := by
      induction x generalizing y with | nil => simp [addTriBins] | cons _ _ ih => cases y <;> simp [addTriBins, ih, Nat.succ_max_succ]
    have hgetL : ∀ (p q : TriBins) (j : Nat), ((addTriBins p q).getD j []).length = max (p.getD j []).length (q.getD j []).length := by
      intro p; induction p with | nil => simp [addTriBins] | cons _ _ ih => intro q j; cases q with | nil => simp [addTriBins] | cons _ _ => cases j <;> simp [addTriBins, hlar, ih]
    refine ⟨by rw [hlen]; exact max_le hx.1 hy.1, fun a _ => ?_⟩
    rw [hgetL]
    exact max_le (by by_cases h : a < x.length; exact hx.2 a h; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)])
      (by by_cases h : a < y.length; exact hy.2 a h; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)])
  have hbd_sc (c : Int) {x : TriBins} (hx : BoundedBinsDeg 8 x) : BoundedBinsDeg 8 (scaleTriBins c x) := by
    unfold scaleTriBins; split_ifs
    · exact ⟨by simp, by simp⟩
    · exact hx
    · exact ⟨by simpa using hx.1, fun a ha => by simp only [List.length_map] at ha; simpa [List.getD_eq_getElem?_getD, ha] using hx.2 a ha⟩
  have h16 {x : TriBins} (hx : BoundedBinsDeg 8 x) : ∀ a < x.length, (x.getD a []).length ≤ 16 := fun a ha => by have := hx.2 a ha; omega
  have hadd_ab {x y : TriBins} (hx : BoundedBinsDeg 8 x) (hy : BoundedBinsDeg 8 y) :
      triBinsToPolyAB (addTriBins x y) = mergeAddPoly (triBinsToPolyAB x) (triBinsToPolyAB y) := by
    refine sortedNZ_ext (triBinsToPolyAB_spec _ (h16 (hbd_add hx hy))).1
      (mergeAddPoly_spec (triBinsToPolyAB_spec x (h16 hx)).1 (triBinsToPolyAB_spec y (h16 hy)).1).1 fun k => ?_
    rw [(mergeAddPoly_spec (triBinsToPolyAB_spec x (h16 hx)).1 (triBinsToPolyAB_spec y (h16 hy)).1).2 k,
        polyCoeff_triBinsToPolyAB_simple _ (h16 (hbd_add hx hy)) k,
        polyCoeff_triBinsToPolyAB_simple x (h16 hx) k, polyCoeff_triBinsToPolyAB_simple y (h16 hy) k, hget_add]
  have hsc_ab (c : Int) {x : TriBins} (hx : BoundedBinsDeg 8 x) :
      triBinsToPolyAB (scaleTriBins c x) = RankCert.scalePoly c (triBinsToPolyAB x) := by
    refine sortedNZ_ext (triBinsToPolyAB_spec _ (h16 (hbd_sc c hx))).1
      (scalePoly_spec c (triBinsToPolyAB_spec x (h16 hx)).1).1 fun k => ?_
    rw [(scalePoly_spec c (triBinsToPolyAB_spec x (h16 hx)).1).2 k,
        polyCoeff_triBinsToPolyAB_simple _ (h16 (hbd_sc c hx)) k,
        polyCoeff_triBinsToPolyAB_simple x (h16 hx) k, hget_sc]; ring
  unfold combineRoleBins combineRolePoly
  split_ifs with hr
  · exact ⟨h0, rfl⟩
  · rcases roleRates rRaw with ⟨w0, w1, w2, w3⟩
    have hb1 := hbd_sc w0 h1; have hb2 := hbd_sc w1 h2; have hb3 := hbd_sc w2 h3; have hb4 := hbd_sc w3 h4
    refine ⟨hbd_add (hbd_add hb1 hb2) (hbd_add hb3 hb4), ?_⟩
    rw [hadd_ab (hbd_add hb1 hb2) (hbd_add hb3 hb4), hadd_ab hb1 hb2, hadd_ab hb3 hb4,
        hsc_ab w0 h1, hsc_ab w1 h2, hsc_ab w2 h3, hsc_ab w3 h4]

private theorem checkOneGroup_of_fast {sh outR k m N : Nat}
    {totB : List (List TriPoly)} {shfB : List (List TriBins)}
    {totOrig shfOrig : List (List PolyAB)}
    (htotBd : ∀ bIdx, BoundedDeg 8 ((totB.getD bIdx []).getD k []))
    (hshfBd : ∀ bIdx, BoundedBinsDeg 8 ((shfB.getD bIdx []).getD k []))
    (htot : ∀ bIdx, triToPolyAB ((totB.getD bIdx []).getD k []) = getBasisPoly totOrig bIdx k)
    (hshf : ∀ bIdx, triBinsToPolyAB ((shfB.getD bIdx []).getD k []) = getBasisPoly shfOrig bIdx k)
    (hok : checkOneGroupFast sh outR k m N totB shfB = true) :
    checkOneGroup sh outR k m N totOrig shfOrig k = true := by
  unfold checkOneGroupFast at hok
  unfold checkOneGroup
  dsimp only at hok ⊢
  split_ifs at hok with hwf
  · cases hok
  · rw [if_neg hwf]
    split_ifs at hok with hr0 hr1
    · rw [if_pos hr0]
      cases hpf : buildPrefsFast k m ((totB.getD 0 []).getD k []) ((shfB.getD 0 []).getD k []) with
      | none => rw [hpf] at hok; cases hok
      | some rows =>
        rw [hpf] at hok
        have hp := buildPrefsFast_eq_pairPrefs (htotBd 0) (hshfBd 0) hpf
        rw [htot 0, hshf 0] at hp
        rw [hp]; exact hok
    · rw [if_neg hr0, if_pos hr1]
      have ht1 := combineRoleTri_eq 1 _ _ _ _ _ (htotBd 0) (htotBd 1) (htotBd 2) (htotBd 3) (htotBd 4)
      have hs1 := combineRoleBins_eq 1 _ _ _ _ _ (hshfBd 0) (hshfBd 1) (hshfBd 2) (hshfBd 3) (hshfBd 4)
      cases hpf : buildPrefsFast k m (combineRoleTri 1 _ _ _ _ _) (combineRoleBins 1 _ _ _ _ _) with
      | none => rw [hpf] at hok; cases hok
      | some rows =>
        rw [hpf] at hok
        have hp := buildPrefsFast_eq_pairPrefs ht1.1 hs1.1 hpf
        rw [ht1.2, hs1.2, htot 0, htot 1, htot 2, htot 3, htot 4, hshf 0, hshf 1, hshf 2, hshf 3, hshf 4] at hp
        rw [hp]; exact hok
    · rw [if_neg hr0, if_neg hr1]
      have ht2 := combineRoleTri_eq 2 _ _ _ _ _ (htotBd 0) (htotBd 1) (htotBd 2) (htotBd 3) (htotBd 4)
      have hs2 := combineRoleBins_eq 2 _ _ _ _ _ (hshfBd 0) (hshfBd 1) (hshfBd 2) (hshfBd 3) (hshfBd 4)
      have ht3 := combineRoleTri_eq 3 _ _ _ _ _ (htotBd 0) (htotBd 1) (htotBd 2) (htotBd 3) (htotBd 4)
      have hs3 := combineRoleBins_eq 3 _ _ _ _ _ (hshfBd 0) (hshfBd 1) (hshfBd 2) (hshfBd 3) (hshfBd 4)
      have ht4 := combineRoleTri_eq 4 _ _ _ _ _ (htotBd 0) (htotBd 1) (htotBd 2) (htotBd 3) (htotBd 4)
      have hs4 := combineRoleBins_eq 4 _ _ _ _ _ (hshfBd 0) (hshfBd 1) (hshfBd 2) (hshfBd 3) (hshfBd 4)
      have ht5 := combineRoleTri_eq 5 _ _ _ _ _ (htotBd 0) (htotBd 1) (htotBd 2) (htotBd 3) (htotBd 4)
      have hs5 := combineRoleBins_eq 5 _ _ _ _ _ (hshfBd 0) (hshfBd 1) (hshfBd 2) (hshfBd 3) (hshfBd 4)
      cases hp2 : buildPrefsFast k m (combineRoleTri 2 _ _ _ _ _) (combineRoleBins 2 _ _ _ _ _) with
      | none => rw [hp2] at hok; cases hok
      | some r2 =>
        cases hp3 : buildPrefsFast k m (combineRoleTri 3 _ _ _ _ _) (combineRoleBins 3 _ _ _ _ _) with
        | none => rw [hp2, hp3] at hok; cases hok
        | some r3 =>
          cases hp4 : buildPrefsFast k m (combineRoleTri 4 _ _ _ _ _) (combineRoleBins 4 _ _ _ _ _) with
          | none => rw [hp2, hp3, hp4] at hok; cases hok
          | some r4 =>
            cases hp5 : buildPrefsFast k m (combineRoleTri 5 _ _ _ _ _) (combineRoleBins 5 _ _ _ _ _) with
            | none => rw [hp2, hp3, hp4, hp5] at hok; cases hok
            | some r5 =>
              rw [hp2, hp3, hp4, hp5] at hok
              have e2 := buildPrefsFast_eq_pairPrefs ht2.1 hs2.1 hp2
              have e3 := buildPrefsFast_eq_pairPrefs ht3.1 hs3.1 hp3
              have e4 := buildPrefsFast_eq_pairPrefs ht4.1 hs4.1 hp4
              have e5 := buildPrefsFast_eq_pairPrefs ht5.1 hs5.1 hp5
              rw [ht2.2, hs2.2, htot 0, htot 1, htot 2, htot 3, htot 4, hshf 0, hshf 1, hshf 2, hshf 3, hshf 4] at e2
              rw [ht3.2, hs3.2, htot 0, htot 1, htot 2, htot 3, htot 4, hshf 0, hshf 1, hshf 2, hshf 3, hshf 4] at e3
              rw [ht4.2, hs4.2, htot 0, htot 1, htot 2, htot 3, htot 4, hshf 0, hshf 1, hshf 2, hshf 3, hshf 4] at e4
              rw [ht5.2, hs5.2, htot 0, htot 1, htot 2, htot 3, htot 4, hshf 0, hshf 1, hshf 2, hshf 3, hshf 4] at e5
              rw [e2, e3, e4, e5]; exact hok

private theorem powTri_succ (n : Nat) (c10 c01 c00 : Int) (p : PolyAB) :
    powTri (n + 1) c10 c01 c00 p = mulTri (powTri n c10 c01 c00 p) c10 c01 c00 := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => exact ih (mulTri p c10 c01 c00)

private theorem addList_length {α : Type} (add : α → α → α) (xs ys : List α) :
    (addList add xs ys).length = max xs.length ys.length := by
  induction xs generalizing ys with
  | nil => simp [addList]
  | cons _ _ ih => cases ys <;> simp [addList, ih, Nat.succ_max_succ]

private theorem addList_getD {α : Type} (add : α → α → α) (d : α) (xs ys : List α) (i : Nat) :
    (addList add xs ys).getD i d =
      if i < xs.length then
        if i < ys.length then add (xs.getD i d) (ys.getD i d) else xs.getD i d
      else ys.getD i d := by
  induction xs generalizing ys i with
  | nil => simp [addList]
  | cons x xs ih =>
    cases ys with
    | nil =>
      simp only [addList, List.length_nil, Nat.not_lt_zero, if_false]
      by_cases hi : i < (x :: xs).length
      · simp [hi]
      · simp [hi, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    | cons y ys =>
      cases i with
      | zero => simp [addList]
      | succ i' => simpa [addList] using ih ys i'

private theorem filterActiveAB_spec (km : Nat) (sgn : Int) (hsgn : sgn ≠ 0) {p : PolyAB} (hp : SortedNZ p) :
    SortedNZ (filterActiveAB km sgn p) ∧
    ∀ k, polyCoeff (filterActiveAB km sgn p) k =
      if k / 16 + k % 16 < km then sgn * polyCoeff p k else 0 := by
  have hshift (x : Nat) : (x >>> 4) + (x &&& 15) = x / 16 + x % 16 := by
    have h1 : x >>> 4 = x / 16 := by rw [Nat.shiftRight_eq_div_pow]; rfl
    have h2 : x &&& 15 = x % 16 := by
      have : (15 : Nat) = 2 ^ 4 - 1 := rfl
      rw [this, Nat.and_two_pow_sub_one_eq_mod]; rfl
    omega
  have hmem_sub : ∀ (ls : PolyAB) (y : Nat × Int),
      y ∈ filterActiveAB km sgn ls → ∃ v, (y.1, v) ∈ ls := by
    intro ls; induction ls with
    | nil => intro _ h; cases h
    | cons kv ps ih =>
      intro y hy
      simp only [filterActiveAB, List.foldr_cons] at hy
      split_ifs at hy
      · rcases List.mem_cons.mp hy with rfl | h'
        · exact ⟨kv.2, List.mem_cons_self _ _⟩
        · obtain ⟨v, hv⟩ := ih y h'; exact ⟨v, List.mem_cons_of_mem _ hv⟩
      · obtain ⟨v, hv⟩ := ih y hy; exact ⟨v, List.mem_cons_of_mem _ hv⟩
  induction p with
  | nil =>
    refine ⟨⟨List.Pairwise.nil, by simp⟩, fun k => by simp [filterActiveAB, polyCoeff]⟩
  | cons kv ps ih =>
    rcases List.pairwise_cons.mp hp.1 with ⟨hkv_lt, hps_pw⟩
    have hkv_nz : kv.2 ≠ 0 := hp.2 kv (List.mem_cons_self _ _)
    have hps_snz : SortedNZ ps := ⟨hps_pw, fun x hx => hp.2 x (List.mem_cons_of_mem _ hx)⟩
    obtain ⟨hsub_snz, hsub_co⟩ := ih hps_snz
    have hzero_ps : polyCoeff ps kv.1 = 0 := by
      unfold polyCoeff
      have hnone : ps.find? (fun x => x.1 == kv.1) = none := by
        rw [List.find?_eq_none]; intro x hx; have := hkv_lt x hx; simp; omega
      simp [hnone]
    have hzero_f : polyCoeff (filterActiveAB km sgn ps) kv.1 = 0 := by
      rw [hsub_co, hzero_ps, mul_zero]; split_ifs <;> rfl
    simp only [filterActiveAB, List.foldr_cons, hshift]
    split_ifs with hact
    · refine ⟨⟨List.pairwise_cons.mpr ⟨fun y hy => ?_, hsub_snz.1⟩, fun y hy => ?_⟩, fun k => ?_⟩
      · obtain ⟨v, hv⟩ := hmem_sub ps y hy; exact hkv_lt (y.1, v) hv
      · rcases List.mem_cons.mp hy with rfl | h'
        · exact mul_ne_zero hsgn hkv_nz
        · exact hsub_snz.2 y h'
      · by_cases hk : k = kv.1
        · subst hk; simp [polyCoeff, hact]
        · have hne : (kv.1 == k) = false := beq_false_of_ne (Ne.symm hk)
          have hco1 : polyCoeff ((kv.1, sgn * kv.2) :: filterActiveAB km sgn ps) k = polyCoeff (filterActiveAB km sgn ps) k := by
            simp [polyCoeff, hne]
          have hco2 : polyCoeff (kv :: ps) k = polyCoeff ps k := by simp [polyCoeff, hne]
          rw [hco1, hco2, hsub_co]
    · refine ⟨hsub_snz, fun k => ?_⟩
      by_cases hk : k = kv.1
      · subst hk; rw [hzero_f, if_neg hact]
      · have hne : (kv.1 == k) = false := beq_false_of_ne (Ne.symm hk)
        have hco2 : polyCoeff (kv :: ps) k = polyCoeff ps k := by simp [polyCoeff, hne]
        rw [hco2, hsub_co]

private def BoundedDegZ (d : Nat) (pz : TriPolyZ) : Prop :=
  ∀ p ∈ pz, BoundedDeg d p

private def evalTriZGo (p : Int) (a b : Nat) : TriPolyZ → Int
  | [] => 0
  | t :: ts => triGet t a b * p + evalTriZGo (p * uBase) a b ts

private def evalTriZ (pz : TriPolyZ) (a b : Nat) : Int :=
  evalTriZGo 1 a b pz

private theorem evalTriZGo_mul (p q : Int) (a b : Nat) (pz : TriPolyZ) :
    evalTriZGo (p * q) a b pz = p * evalTriZGo q a b pz := by
  induction pz generalizing q with
  | nil => simp [evalTriZGo]
  | cons t ts ih =>
    simp only [evalTriZGo, mul_assoc, ih (q * uBase)]; ring

private theorem evalTriZ_cons (t : TriPoly) (ts : TriPolyZ) (a b : Nat) :
    evalTriZ (t :: ts) a b = triGet t a b + uBase * evalTriZ ts a b := by
  unfold evalTriZ; simp only [evalTriZGo, mul_one, one_mul]
  have := evalTriZGo_mul uBase 1 a b ts
  simpa [mul_one] using congrArg (triGet t a b + ·) this

private theorem evalTriZ_addTriZ (x y : TriPolyZ) (a b : Nat) :
    evalTriZ (addTriZ x y) a b = evalTriZ x a b + evalTriZ y a b := by
  induction x generalizing y with
  | nil => simp [addTriZ, evalTriZ, evalTriZGo]
  | cons t1 ts1 ih =>
    cases y with
    | nil => simp [addTriZ, evalTriZ, evalTriZGo]
    | cons t2 ts2 =>
      simp only [addTriZ, evalTriZ_cons, triGet_addTri, ih ts2]; ring

private theorem boundedDeg_addTri {n : Nat} {x y : TriPoly} (hx : BoundedDeg n x) (hy : BoundedDeg n y) :
    BoundedDeg n (addTri x y) := by
  have hlar : ∀ (r1 r2 : RowInt), (addRow r1 r2).length = max r1.length r2.length := by
    intro r1; induction r1 with | nil => simp [addRow] | cons _ _ ih => intro r2; cases r2 <;> simp [addRow, ih, Nat.succ_max_succ]
  have hlen : (addTri x y).length = max x.length y.length := by
    induction x generalizing y with | nil => simp [addTri] | cons _ _ ih => cases y <;> simp [addTri, ih, Nat.succ_max_succ]
  have hgetL : ∀ (u v : TriPoly) (i : Nat), ((addTri u v).getD i []).length = max (u.getD i []).length (v.getD i []).length := by
    intro u; induction u with | nil => simp [addTri] | cons _ _ ih => intro v i; cases v with | nil => simp [addTri] | cons _ _ => cases i <;> simp [addTri, hlar, ih]
  refine ⟨by rw [hlen]; exact max_le hx.1 hy.1, fun a _ => ?_⟩
  rw [hgetL]
  exact max_le (by by_cases h : a < x.length; exact hx.2 a h; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)])
    (by by_cases h : a < y.length; exact hy.2 a h; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)])

private theorem boundedDeg_scaleTri (c : Int) {n : Nat} {x : TriPoly} (hx : BoundedDeg n x) :
    BoundedDeg n (scaleTri c x) := by
  have hlr : ∀ r : RowInt, (scaleRow c r).length = r.length := by
    intro r; induction r with | nil => rfl | cons _ _ ih => simp [scaleRow, ih]
  unfold scaleTri; split_ifs
  · exact ⟨by simp, by simp⟩
  · exact hx
  · exact ⟨by simpa using hx.1, fun a ha => by simp only [List.length_map] at ha; simpa [List.getD_eq_getElem?_getD, ha, hlr] using hx.2 a ha⟩

private theorem boundedDegZ_addTriZ {d : Nat} {x y : TriPolyZ}
    (hx : BoundedDegZ d x) (hy : BoundedDegZ d y) : BoundedDegZ d (addTriZ x y) := by
  induction x generalizing y with
  | nil => exact hy
  | cons t1 ts1 ih =>
    cases y with
    | nil => exact hx
    | cons t2 ts2 =>
      intro p hp; rcases List.mem_cons.mp hp with rfl | hp'
      · exact boundedDeg_addTri (hx t1 (List.mem_cons_self _ _)) (hy t2 (List.mem_cons_self _ _))
      · exact ih (fun q hq => hx q (List.mem_cons_of_mem _ hq)) (fun q hq => hy q (List.mem_cons_of_mem _ hq)) p hp'

private theorem evalTriZ_scaleTriZ (c : Int) (x : TriPolyZ) (a b : Nat) :
    evalTriZ (scaleTriZ c x) a b = c * evalTriZ x a b := by
  unfold scaleTriZ; split_ifs with h0 h1
  · simp only [beq_iff_eq] at h0; simp [h0, evalTriZ, evalTriZGo]
  · simp only [beq_iff_eq] at h1; simp [h1]
  · induction x with
    | nil => simp [evalTriZ, evalTriZGo]
    | cons t ts ih => simp only [List.map_cons, evalTriZ_cons, triGet_scaleTri, ih]; ring

private theorem boundedDegZ_scaleTriZ (c : Int) {d : Nat} {x : TriPolyZ}
    (hx : BoundedDegZ d x) : BoundedDegZ d (scaleTriZ c x) := by
  unfold scaleTriZ; split_ifs
  · intro _ h; cases h
  · exact hx
  · intro p hp; rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩; exact boundedDeg_scaleTri c (hx q hq)

private theorem triGet_mulTriFast {d : Nat} (hd : d ≤ 7) {p : TriPoly}
    (hp : BoundedDeg d p) (c10 c01 c00 : Int) (k : Nat) :
    triGet (mulTriFast p c10 c01 c00) (k / 16) (k % 16) =
      triGet p (k / 16) (k % 16) * c00 +
      (if 1 ≤ k then triGet p ((k - 1) / 16) ((k - 1) % 16) * c01 else 0) +
      (if 16 ≤ k then triGet p ((k - 16) / 16) ((k - 16) % 16) * c10 else 0) := by
  obtain ⟨hbd, heq⟩ := triToPolyAB_mulTriFast hd hp c10 c01 c00
  have hp16 : ∀ a < p.length, (p.getD a []).length ≤ 16 := fun a ha => by have := hp.2 a ha; omega
  have hbd16 : ∀ a < (mulTriFast p c10 c01 c00).length, ((mulTriFast p c10 c01 c00).getD a []).length ≤ 16 :=
    fun a ha => by have := hbd.2 a ha; omega
  have hsp := (triToPolyAB_spec p hp16).1
  rw [← polyCoeff_triToPolyAB_simple _ hbd16 k, heq]
  unfold mulTri
  rw [(mergeAddPoly_spec (mergeAddPoly_spec (scalePoly_spec c00 hsp).1 (shiftScalePoly_spec 1 c01 hsp).1).1 (shiftScalePoly_spec 16 c10 hsp).1).2 k,
      (mergeAddPoly_spec (scalePoly_spec c00 hsp).1 (shiftScalePoly_spec 1 c01 hsp).1).2 k,
      (scalePoly_spec c00 hsp).2 k, (shiftScalePoly_spec 1 c01 hsp).2 k, (shiftScalePoly_spec 16 c10 hsp).2 k,
      polyCoeff_triToPolyAB_simple p hp16, polyCoeff_triToPolyAB_simple p hp16, polyCoeff_triToPolyAB_simple p hp16]

private theorem mulTri_spec {p : PolyAB} (hp : SortedNZ p) (c10 c01 c00 : Int) :
    SortedNZ (mulTri p c10 c01 c00) ∧
    ∀ k, polyCoeff (mulTri p c10 c01 c00) k =
      polyCoeff p k * c00 +
      (if 1 ≤ k then polyCoeff p (k - 1) * c01 else 0) +
      (if 16 ≤ k then polyCoeff p (k - 16) * c10 else 0) := by
  have h1 := scalePoly_spec c00 hp
  have h2 := shiftScalePoly_spec 1 c01 hp
  have h3 := shiftScalePoly_spec 16 c10 hp
  have h12 := mergeAddPoly_spec h1.1 h2.1
  have h123 := mergeAddPoly_spec h12.1 h3.1
  refine ⟨h123.1, fun k => ?_⟩
  unfold mulTri; rw [h123.2 k, h12.2 k, h1.2 k, h2.2 k, h3.2 k]

private theorem evalTriZ_map_mulTriFast {d : Nat} (hd : d ≤ 7) {pz : TriPolyZ}
    (hpz : BoundedDegZ d pz) (c10 c01 c00 : Int) :
    BoundedDegZ (d + 1) (pz.map fun p => mulTriFast p c10 c01 c00) ∧
    ∀ k, evalTriZ (pz.map fun p => mulTriFast p c10 c01 c00) (k / 16) (k % 16) =
      evalTriZ pz (k / 16) (k % 16) * c00 +
      (if 1 ≤ k then evalTriZ pz ((k - 1) / 16) ((k - 1) % 16) * c01 else 0) +
      (if 16 ≤ k then evalTriZ pz ((k - 16) / 16) ((k - 16) % 16) * c10 else 0) := by
  refine ⟨fun q hq => by rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩; exact (triToPolyAB_mulTriFast hd (hpz p hp) c10 c01 c00).1, fun k => ?_⟩
  induction pz with
  | nil => simp [evalTriZ, evalTriZGo]
  | cons t ts ih =>
    have ht := hpz t (List.mem_cons_self _ _)
    have hts : BoundedDegZ d ts := fun q hq => hpz q (List.mem_cons_of_mem _ hq)
    simp only [List.map_cons, evalTriZ_cons, triGet_mulTriFast hd ht c10 c01 c00 k, ih hts]
    split_ifs <;> ring

private theorem evalTriZ_mulTriZConst {d : Nat} (hd : d ≤ 7) {pz : TriPolyZ}
    (hpz : BoundedDegZ d pz) (c : Int × Int × Int) {pOrig : PolyAB} (hso : SortedNZ pOrig)
    (heq : ∀ k, evalTriZ pz (k / 16) (k % 16) = polyCoeff pOrig k) :
    BoundedDegZ (d + 1) (mulTriZConst pz c) ∧
    SortedNZ (mulTri pOrig c.1 c.2.1 c.2.2) ∧
    ∀ k, evalTriZ (mulTriZConst pz c) (k / 16) (k % 16) = polyCoeff (mulTri pOrig c.1 c.2.1 c.2.2) k := by
  obtain ⟨hbd, hev⟩ := evalTriZ_map_mulTriFast hd hpz c.1 c.2.1 c.2.2
  obtain ⟨hm_snz, hm_co⟩ := mulTri_spec hso c.1 c.2.1 c.2.2
  refine ⟨hbd, hm_snz, fun k => ?_⟩
  rw [mulTriZConst, hev k, hm_co k, heq k, heq (k - 1), heq (k - 16)]

private theorem evalTriZ_mulTriZ {d : Nat} (hd : d ≤ 7) {pz : TriPolyZ}
    (hpz : BoundedDegZ d pz) (f0 : Int × Int × Int) (fz : Int × Int)
    {pOrig : PolyAB} (hso : SortedNZ pOrig)
    (heq : ∀ k, evalTriZ pz (k / 16) (k % 16) = polyCoeff pOrig k) :
    BoundedDegZ (d + 1) (mulTriZ pz f0 fz) ∧
    SortedNZ (mulTri pOrig (f0.1 + fz.1 * uBase) (f0.2.1 + fz.2 * uBase) f0.2.2) ∧
    ∀ k, evalTriZ (mulTriZ pz f0 fz) (k / 16) (k % 16) =
      polyCoeff (mulTri pOrig (f0.1 + fz.1 * uBase) (f0.2.1 + fz.2 * uBase) f0.2.2) k := by
  obtain ⟨hbd0, hev0⟩ := evalTriZ_map_mulTriFast hd hpz f0.1 f0.2.1 f0.2.2
  obtain ⟨hbd1, hev1⟩ := evalTriZ_map_mulTriFast hd hpz fz.1 fz.2 0
  obtain ⟨hm_snz, hm_co⟩ := mulTri_spec hso (f0.1 + fz.1 * uBase) (f0.2.1 + fz.2 * uBase) f0.2.2
  have hbd_p1 : BoundedDegZ (d + 1) (if fz.1 == 0 && fz.2 == 0 then [] else [] :: pz.map fun p => mulTriFast p fz.1 fz.2 0) := by
    split_ifs
    · intro _ h; cases h
    · intro q hq; rcases List.mem_cons.mp hq with rfl | hq'
      · exact ⟨by simp, by simp⟩
      · exact hbd1 q hq'
  refine ⟨boundedDegZ_addTriZ hbd0 hbd_p1, hm_snz, fun k => ?_⟩
  unfold mulTriZ
  rw [evalTriZ_addTriZ, hev0 k, hm_co k, heq k, heq (k - 1), heq (k - 16)]
  have hp1_ev : evalTriZ (if fz.1 == 0 && fz.2 == 0 then [] else [] :: pz.map fun p => mulTriFast p fz.1 fz.2 0) (k / 16) (k % 16) =
      uBase * ((if 1 ≤ k then polyCoeff pOrig (k - 1) * fz.2 else 0) +
               (if 16 ≤ k then polyCoeff pOrig (k - 16) * fz.1 else 0)) := by
    split_ifs with hz
    · simp only [Bool.and_eq_true, beq_iff_eq] at hz
      rcases hz with ⟨h1, h2⟩; simp [h1, h2, evalTriZ, evalTriZGo]
    · rw [evalTriZ_cons, show triGet [] (k / 16) (k % 16) = 0 by rfl, zero_add, hev1 k,
          mul_zero, zero_add, heq (k - 1), heq (k - 16)]
  rw [hp1_ev]; split_ifs <;> ring

private theorem truncateTri_spec (km : Nat) {p : TriPoly} (hp : BoundedDeg 8 p) :
    BoundedDeg 8 (truncateTri km p) ∧
    ∀ a b, triGet (truncateTri km p) a b = if a + b < km then triGet p a b else 0 := by
  have haux : ∀ (rem : Nat) (q : TriPoly),
      (∀ i < q.length, (q.getD i []).length ≤ 8 - i + 1) → q.length ≤ 9 →
      (truncateTriAux rem q).length ≤ q.length ∧
      (∀ i < (truncateTriAux rem q).length, ((truncateTriAux rem q).getD i []).length ≤ (q.getD i []).length) ∧
      ∀ a b, triGet (truncateTriAux rem q) a b = if a + b < rem then triGet q a b else 0 := by
    intro rem; induction rem with
    | zero => intro q _ _; exact ⟨by simp [truncateTriAux], by simp [truncateTriAux], fun a b => by simp [truncateTriAux, triGet]⟩
    | succ rem ih =>
      intro q hq hl
      cases q with
      | nil => exact ⟨by simp [truncateTriAux], by simp [truncateTriAux], fun a b => by simp [truncateTriAux, triGet]⟩
      | cons r rs =>
        obtain ⟨hl', hr', hg'⟩ := ih rs (fun i hi => by have := hq (i + 1) (by simp; omega); simpa using this.trans (by omega)) (by simp at hl; omega)
        refine ⟨by simp [truncateTriAux]; omega, fun i hi => ?_, fun a b => ?_⟩
        · cases i with
          | zero => simp [truncateTriAux]
          | succ i' =>
            simp only [truncateTriAux, List.length_cons, List.getD_cons_succ] at hi ⊢
            exact hr' i' (by omega)
        · cases a with
          | zero =>
            simp only [truncateTriAux, triGet, List.getD_cons_zero, Nat.zero_add]
            by_cases hb : b < rem + 1
            · rw [if_pos hb]
              simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hb]
            · rw [if_neg hb]
              simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega : (r.take (rem + 1)).length ≤ b), Option.getD_none]
          | succ a' =>
            simp only [truncateTriAux, triGet, List.getD_cons_succ]
            have := hg' a' b
            simpa [triGet, show a' + 1 + b < rem + 1 ↔ a' + b < rem by omega] using this
  obtain ⟨hl, hr, hg⟩ := haux km p hp.2 hp.1
  exact ⟨⟨hl.trans hp.1, fun a ha => (hr a ha).trans (hp.2 a (lt_of_lt_of_le ha hl))⟩, hg⟩

private theorem evalBins_shiftBins (n : Nat) (bs : Bins16) :
    evalBins (shiftBins n bs) = uBase ^ n * evalBins bs := by
  have hgo : ∀ (p q : Int) (ls : Bins16), evalBins.go (p * q) ls = p * evalBins.go q ls := by
    intro p q ls; induction ls generalizing q with
    | nil => simp [evalBins.go]
    | cons x xs ih => simp only [evalBins.go, mul_assoc, ih (q * uBase)]; ring
  induction n with
  | zero => simp [shiftBins]
  | succ n ih =>
    unfold shiftBins evalBins
    simp only [evalBins.go, zero_mul, zero_add, one_mul]
    have h1 := hgo uBase 1 (shiftBins n bs)
    simp only [mul_one] at h1
    rw [h1]; unfold evalBins at ih; rw [ih, pow_succ]; ring

private theorem evalBins_addTriConvolve (shift : Nat) (cf : List (Nat × Int))
    {acc : TriBins} {p : TriPoly} (hacc : BoundedBinsDeg 8 acc) (hp : BoundedDeg 8 p) :
    BoundedBinsDeg 8 (addTriConvolve shift cf acc p) ∧
    ∀ a b, evalBins (triBinsGet (addTriConvolve shift cf acc p) a b) =
      evalBins (triBinsGet acc a b) + triGet p a b * uBase ^ shift * evalCf cf := by
  have hfold_cell (v : Int) (b0 : Bins16) :
      evalBins (cf.foldl (fun b (jb, cv) => addBins b (shiftBins (shift + jb) [v * cv])) b0) =
      evalBins b0 + v * uBase ^ shift * evalCf cf := by
    have hgo : ∀ (ls : List (Nat × Int)) (bInit : Bins16) (cInit : Int),
        evalBins (ls.foldl (fun b (jb, cv) => addBins b (shiftBins (shift + jb) [v * cv])) bInit) =
        evalBins bInit + v * uBase ^ shift * (ls.foldl (fun s (jb, cv) => s + cv * uBase ^ jb) cInit - cInit) := by
      intro ls; induction ls with
      | nil => intros; simp
      | cons kv rest ih =>
        intro bInit cInit
        simp only [List.foldl_cons]
        rw [ih _ (cInit + kv.2 * uBase ^ kv.1), evalBins_add, evalBins_shiftBins]
        have h1 : evalBins [v * kv.2] = v * kv.2 := by simp [evalBins, evalBins.go]
        rw [h1, pow_add]
        have hcf_lin : ∀ (xs : List (Nat × Int)) (a : Int),
            xs.foldl (fun s (jb, cv) => s + cv * uBase ^ jb) a = a + xs.foldl (fun s (jb, cv) => s + cv * uBase ^ jb) 0 := by
          intro xs; induction xs with
          | nil => intro a; simp
          | cons y ys ihy => intro a; simp only [List.foldl_cons, zero_add]; rw [ihy (a + y.2 * uBase ^ y.1), ihy (y.2 * uBase ^ y.1)]; ring
        rw [hcf_lin rest (cInit + kv.2 * uBase ^ kv.1)]; ring
    have := hgo cf b0 0
    simpa [evalCf] using this
  have hrow : ∀ (bs : List Bins16) (r : RowInt),
      (addRowConvolve shift cf bs r).length = max bs.length r.length ∧
      ∀ b, evalBins ((addRowConvolve shift cf bs r).getD b []) =
        evalBins (bs.getD b []) + r.getD b 0 * uBase ^ shift * evalCf cf := by
    intro bs r; induction r generalizing bs with
    | nil => exact ⟨by simp [addRowConvolve], fun b => by simp [addRowConvolve]⟩
    | cons v vs ih =>
      cases bs with
      | nil =>
        obtain ⟨hl, hg⟩ := ih []
        refine ⟨by simp [addRowConvolve, hl], fun b => ?_⟩
        cases b with
        | zero =>
          simp only [addRowConvolve, List.getD_cons_zero, List.getD_nil]
          split_ifs with hv
          · simp only [beq_iff_eq] at hv; simp [hv, evalBins, evalBins.go]
          · rw [hfold_cell v []]; simp [evalBins, evalBins.go]
        | succ b' => simpa [addRowConvolve] using hg b'
      | cons b0 bs' =>
        obtain ⟨hl, hg⟩ := ih bs'
        refine ⟨by simp [addRowConvolve, hl, Nat.succ_max_succ], fun b => ?_⟩
        cases b with
        | zero =>
          simp only [addRowConvolve, List.getD_cons_zero]
          split_ifs with hv
          · simp only [beq_iff_eq] at hv; simp [hv]
          · exact hfold_cell v b0
        | succ b' => simpa [addRowConvolve] using hg b'
  have hlen : ∀ (tb : TriBins) (q : TriPoly),
      (addTriConvolve shift cf tb q).length = max tb.length q.length ∧
      (∀ i, ((addTriConvolve shift cf tb q).getD i []).length = max (tb.getD i []).length (q.getD i []).length) ∧
      ∀ a b, evalBins (triBinsGet (addTriConvolve shift cf tb q) a b) =
        evalBins (triBinsGet tb a b) + triGet q a b * uBase ^ shift * evalCf cf := by
    intro tb q; induction q generalizing tb with
    | nil => exact ⟨by simp [addTriConvolve], fun i => by simp [addTriConvolve], fun a b => by simp [addTriConvolve, triGet]⟩
    | cons r rs ih =>
      cases tb with
      | nil =>
        obtain ⟨hl, hrl, hg⟩ := ih []
        refine ⟨by simp [addTriConvolve, hl], fun i => ?_, fun a b => ?_⟩
        · cases i with
          | zero => simp [addTriConvolve, (hrow [] r).1]
          | succ i' => simpa [addTriConvolve] using hrl i'
        · cases a with
          | zero => simpa [addTriConvolve, triBinsGet, triGet] using (hrow [] r).2 b
          | succ a' => simpa [addTriConvolve, triBinsGet, triGet] using hg a' b
      | cons br brs =>
        obtain ⟨hl, hrl, hg⟩ := ih brs
        refine ⟨by simp [addTriConvolve, hl, Nat.succ_max_succ], fun i => ?_, fun a b => ?_⟩
        · cases i with
          | zero => simp [addTriConvolve, (hrow br r).1]
          | succ i' => simpa [addTriConvolve] using hrl i'
        · cases a with
          | zero => simpa [addTriConvolve, triBinsGet, triGet] using (hrow br r).2 b
          | succ a' => simpa [addTriConvolve, triBinsGet, triGet] using hg a' b
  obtain ⟨hl, hrl, hg⟩ := hlen acc p
  refine ⟨⟨by rw [hl]; exact max_le hacc.1 hp.1, fun a _ => ?_⟩, hg⟩
  rw [hrl a]
  exact max_le (by by_cases h : a < acc.length; exact hacc.2 a h; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)])
    (by by_cases h : a < p.length; exact hp.2 a h; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)])

private theorem convolveTriZ_spec (km : Nat) (cf : List (Nat × Int))
    {acc : TriBins} {pz : TriPolyZ} (hacc : BoundedBinsDeg 8 acc) (hpz : BoundedDegZ 8 pz) :
    BoundedBinsDeg 8 (convolveTriZ km cf acc pz) ∧
    ∀ a b, evalBins (triBinsGet (convolveTriZ km cf acc pz) a b) =
      evalBins (triBinsGet acc a b) + (if a + b < km then evalTriZ pz a b * evalCf cf else 0) := by
  have hgo : ∀ (w : Nat) (cur : TriBins) (ls : TriPolyZ),
      BoundedBinsDeg 8 cur → BoundedDegZ 8 ls →
      BoundedBinsDeg 8 (convolveTriZ.go km cf w cur ls) ∧
      ∀ a b, evalBins (triBinsGet (convolveTriZ.go km cf w cur ls) a b) =
        evalBins (triBinsGet cur a b) + (if a + b < km then uBase ^ w * evalTriZ ls a b * evalCf cf else 0) := by
    intro w cur ls; induction ls generalizing w cur with
    | nil =>
      intro hc _; refine ⟨hc, fun a b => by simp [convolveTriZ.go, evalTriZ, evalTriZGo]⟩
    | cons p ps ih =>
      intro hc hls
      have hp := hls p (List.mem_cons_self _ _)
      have hps : BoundedDegZ 8 ps := fun q hq => hls q (List.mem_cons_of_mem _ hq)
      obtain ⟨ht_bd, ht_get⟩ := truncateTri_spec km hp
      obtain ⟨hc_bd, hc_ev⟩ := evalBins_addTriConvolve w cf hc ht_bd
      obtain ⟨hr_bd, hr_ev⟩ := ih (w + 1) _ hc_bd hps
      refine ⟨hr_bd, fun a b => ?_⟩
      simp only [convolveTriZ.go]
      rw [hr_ev a b, hc_ev a b, ht_get a b, evalTriZ_cons, pow_succ]
      split_ifs <;> ring
  obtain ⟨hbd, hev⟩ := hgo 0 acc pz hacc hpz
  refine ⟨hbd, fun a b => by simpa [convolveTriZ] using hev a b⟩

private theorem groupMasks_sum (N st : Nat) (pt : CornerFast) (f : SplitPolys → Int) :
    (groupMasks N st pt).foldl (fun s p => s + p.1 * f p.2) 0 =
      ([0, 2, 4, 6, 8, 10, 12, 14] : List Nat).foldl
        (fun s mask => s + maskSign mask * f (slotPolysSplit N st pt mask true)) 0 := by
  have hfold_add : ∀ (ls : List (Int × SplitPolys)) (a : Int),
      ls.foldl (fun s p => s + p.1 * f p.2) a = a + ls.foldl (fun s p => s + p.1 * f p.2) 0 := by
    intro ls; induction ls with
    | nil => intro a; simp
    | cons x xs ih => intro a; simp only [List.foldl_cons, zero_add]; rw [ih (a + x.1 * f x.2), ih (x.1 * f x.2)]; ring
  have hins : ∀ (sgn : Int) (sp : SplitPolys) (acc : List (Int × SplitPolys)),
      (insertMaskGroup sgn sp acc).foldl (fun s p => s + p.1 * f p.2) 0 =
        acc.foldl (fun s p => s + p.1 * f p.2) 0 + sgn * f sp := by
    intro sgn sp acc; induction acc with
    | nil => simp [insertMaskGroup]
    | cons wd rest ih =>
      unfold insertMaskGroup
      split_ifs with heq
      · simp only [beq_iff_eq] at heq; subst heq
        simp only [List.foldl_cons, zero_add]
        rw [hfold_add rest ((wd.1 + sgn) * f wd.2), hfold_add rest (wd.1 * f wd.2)]; ring
      · simp only [List.foldl_cons, zero_add]
        rw [hfold_add (insertMaskGroup sgn sp rest) (wd.1 * f wd.2), ih, hfold_add rest (wd.1 * f wd.2)]; ring
  have hfilt : ∀ (ls : List (Int × SplitPolys)),
      (ls.filter fun p => p.1 != 0).foldl (fun s p => s + p.1 * f p.2) 0 =
        ls.foldl (fun s p => s + p.1 * f p.2) 0 := by
    intro ls; induction ls with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.filter_cons]
      split_ifs with hnz
      · simp only [List.foldl_cons, zero_add]
        rw [hfold_add _ (x.1 * f x.2), ih, hfold_add xs (x.1 * f x.2)]
      · have hx0 : x.1 = 0 := by simpa using hnz
        simp only [List.foldl_cons, hx0, zero_mul, zero_add]; exact ih
  unfold groupMasks
  rw [hfilt]
  have hstep : ∀ (ms : List Nat) (acc : List (Int × SplitPolys)) (s0 : Int),
      acc.foldl (fun s p => s + p.1 * f p.2) 0 = s0 →
      (ms.foldl (fun a mask => insertMaskGroup (maskSign mask) (slotPolysSplit N st pt mask true) a) acc).foldl
        (fun s p => s + p.1 * f p.2) 0 =
      ms.foldl (fun s mask => s + maskSign mask * f (slotPolysSplit N st pt mask true)) s0 := by
    intro ms; induction ms with
    | nil => intro acc s0 h; exact h
    | cons m ms ih =>
      intro acc s0 h
      simp only [List.foldl_cons]
      exact ih _ (s0 + maskSign m * f (slotPolysSplit N st pt m true)) (by rw [hins, h])
  exact hstep [0, 2, 4, 6, 8, 10, 12, 14] [] 0 rfl

private def evalSplit (s : SplitSlot) : Int × Int × Int :=
  (s.1.1 + s.2.1 * uBase, s.1.2.1 + s.2.2 * uBase, s.1.2.2)

private theorem slotPolysSplit_false (N st : Nat) (pt : CornerFast) :
    let s := slotPolysSplit N st pt 0 false
    slotPolysCorner N st (cornerToOrig pt) 0 1 = (s.c, s.f.1, (s.s0.1, s.s1.1, s.s2.1, s.s3.1)) := by
  simp only [slotPolysCorner, slotPolysSplit, cornerToOrig, Bool.false_eq_true, if_false, mul_one]
  congr 1 <;> (try rfl)
  · congr 1 <;> (split_ifs <;> ring)
  · refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> (split_ifs <;> simp <;> try ring)

private theorem slotPolysSplit_true (N st : Nat) (pt : CornerFast) (mask : Nat) :
    let s := slotPolysSplit N st pt mask true
    slotPolysCorner N st (cornerToOrig pt) mask uBase =
      (s.c, evalSplit s.f, (evalSplit s.s0, evalSplit s.s1, evalSplit s.s2, evalSplit s.s3)) := by
  simp only [slotPolysCorner, slotPolysSplit, cornerToOrig, evalSplit, if_true, add_zero, zero_add, zero_mul]
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> (split_ifs <;> simp <;> ring)
  · refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> (split_ifs <;> simp <;> ring)

private theorem accumShapeFast_eq {sh : Nat} (hsh : sh = 0 ∨ sh = 1 ∨ sh = 2 ∨ sh = 4 ∨ sh = 5) :
    ∀ mIdx < (mList sh).length,
      let m := (mList sh).getD mIdx 0
      let acc := accumShapeFast sh
      let orig := accumCorners sh m 0 (8 - m)
      ∀ k ≤ 8 - m, ∀ bIdx,
        BoundedDeg 8 (((acc.tot.getD mIdx []).getD bIdx []).getD k []) ∧
        BoundedBinsDeg 8 (((acc.shf.getD mIdx []).getD bIdx []).getD k []) ∧
        triToPolyAB (((acc.tot.getD mIdx []).getD bIdx []).getD k []) = getBasisPoly orig.1 bIdx k ∧
        triBinsToPolyAB (((acc.shf.getD mIdx []).getD bIdx []).getD k []) = getBasisPoly orig.2 bIdx k := by
  intro mIdx hmIdx m acc orig
  have hcorners := buildCornersFast_map_eq hsh
  have hm_eq : m = mIdx ∧ m ≤ 4 ∧ (sh = 0 → m = 0) := by
    rcases hsh with rfl | rfl | rfl | rfl | rfl
    · simp only [mList, List.length_cons, List.length_nil] at hmIdx
      interval_cases mIdx; exact ⟨rfl, by decide, fun _ => rfl⟩
    all_goals
      simp only [mList, List.length_cons, List.length_nil] at hmIdx
      interval_cases mIdx <;> exact ⟨rfl, by decide, by decide⟩
  obtain ⟨hm_idx, hm4, hsh0_m⟩ := hm_eq
  let useMarked : Bool := decide (4 ≤ sh) && decide (1 ≤ m)
  let nb : Nat := if useMarked then 5 else 1
  have hnb_eq : (if sh ≥ 4 && m ≥ 1 then 5 else 1) = nb := by rfl
  have hfold_eq : ∀ (pts : List CornerFast) (aFast : ShapeAcc) (aOrig : List (List PolyAB) × List (List PolyAB)),
      (aFast.shf.getD mIdx []).length = nb →
      aOrig.1.length = nb → aOrig.2.length = nb →
      (∀ k ≤ 8 - m, ∀ bIdx,
        BoundedDeg 8 (((aFast.tot.getD mIdx []).getD bIdx []).getD k []) ∧
        BoundedBinsDeg 8 (((aFast.shf.getD mIdx []).getD bIdx []).getD k []) ∧
        triToPolyAB (((aFast.tot.getD mIdx []).getD bIdx []).getD k []) = getBasisPoly aOrig.1 bIdx k ∧
        triBinsToPolyAB (((aFast.shf.getD mIdx []).getD bIdx []).getD k []) = getBasisPoly aOrig.2 bIdx k) →
      let fEnd := pts.foldl (accumCornerFast sh (shapeRadix sh) (shapeStart sh)) aFast
      let oEnd := (pts.map cornerToOrig).foldl (accumStep sh m 0 (8 - m)) aOrig
      ∀ k ≤ 8 - m, ∀ bIdx,
        BoundedDeg 8 (((fEnd.tot.getD mIdx []).getD bIdx []).getD k []) ∧
        BoundedBinsDeg 8 (((fEnd.shf.getD mIdx []).getD bIdx []).getD k []) ∧
        triToPolyAB (((fEnd.tot.getD mIdx []).getD bIdx []).getD k []) = getBasisPoly oEnd.1 bIdx k ∧
        triBinsToPolyAB (((fEnd.shf.getD mIdx []).getD bIdx []).getD k []) = getBasisPoly oEnd.2 bIdx k := by
    intro pts
    induction pts with
    | nil => intro aFast aOrig _ _ _ hinv; exact hinv
    | cons pt pts ih =>
      intro aFast aOrig hfl ho1 ho2 hinv
      have hlen_bb : ∀ (f : Int × Int × Int) sl, (buildBases useMarked m f sl).length = nb := by
        intro f sl; unfold buildBases nb; cases useMarked <;> rfl
      have hstep_o1 : (accumStep sh m 0 (8 - m) aOrig (cornerToOrig pt)).1.length = nb := by
        unfold accumStep; dsimp only; split_ifs
        · exact ho1
        · rw [addBasisTowers, addList_length, ho1, List.length_map, hlen_bb]; exact Nat.max_self nb
      have hstep_o2 : (accumStep sh m 0 (8 - m) aOrig (cornerToOrig pt)).2.length = nb := by
        unfold accumStep; dsimp only; split_ifs
        · exact ho2
        · rw [addBasisTowers, addList_length, ho2, List.length_map]
          have hfl_m : ∀ (ms : List Nat) (init : List (List PolyAB)), init.length = nb →
              (ms.foldl (fun mAcc mask =>
                let sgn := maskSign mask
                let (cU, fU, slU) := slotPolysCorner (shapeRadix sh) (shapeStart sh) (cornerToOrig pt) mask uBase
                let bsU := buildBases useMarked m fU slU
                let twU := bsU.map fun p0 => buildShfMaskKTower cU sgn m 0 (8 - m) 0 p0
                addBasisTowers mAcc twU) init).length = nb := by
            intro ms; induction ms with
            | nil => intro init hi; exact hi
            | cons _ _ ihm =>
              intro init hi; refine ihm _ ?_
              rw [addBasisTowers, addList_length, hi, List.length_map, hlen_bb]; exact Nat.max_self nb
          rw [hfl_m _ _ (by simp [nb])]; exact Nat.max_self nb
      have hstep_fl : ((accumCornerFast sh (shapeRadix sh) (shapeStart sh) aFast pt).shf.getD mIdx []).length = nb := by
        unfold accumCornerFast; dsimp only
        split_ifs with hcf hsh0 hgrps
        · exact hfl
        · have hm0 : mIdx = 0 := by have := hsh0_m (by simpa using hsh0); omega
          subst hm0; simp [nb, useMarked, hm_idx]
        · cases mIdx with
          | zero => simp [nb, useMarked, hm_idx]
          | succ m' =>
            have htail : (aFast.shf.tail).getD m' [] = aFast.shf.getD (m' + 1) [] := by cases aFast.shf <;> simp
            simpa [htail] using hfl
        · have hloc_len : ∀ (gs : List (Int × SplitPolys)) (l : List (List (List TriPolyZ))),
              (∀ j < 4, (l.getD j []).length = if sh ≥ 4 then 5 else 1) →
              ∀ j < 4, ((gs.foldl (fun l (w, sp) =>
                let e0 : TriPolyZ := [[[1]]]
                let e1 := mulTriZ e0 sp.f.1 sp.f.2
                let e2 := mulTriZ e1 sp.f.1 sp.f.2
                let e3 := mulTriZ e2 sp.f.1 sp.f.2
                let e4 := mulTriZ e3 sp.f.1 sp.f.2
                [stepLocM sh w sp 1 e0 e1 (l.getD 0 []),
                 stepLocM sh w sp 2 e1 e2 (l.getD 1 []),
                 stepLocM sh w sp 3 e2 e3 (l.getD 2 []),
                 stepLocM sh w sp 4 e3 e4 (l.getD 3 [])]) l).getD j []).length = if sh ≥ 4 then 5 else 1 := by
            intro gs; induction gs with
            | nil => intro l hl; exact hl
            | cons _ _ ihg =>
              intro l hl; refine ihg _ fun j hj => ?_
              interval_cases j <;> (unfold stepLocM; split_ifs <;> simp <;> omega)
          have hinit_loc : ∀ j < 4, (([List.replicate (if sh ≥ 4 then 5 else 1) [],
              List.replicate (if sh ≥ 4 then 5 else 1) [],
              List.replicate (if sh ≥ 4 then 5 else 1) [],
              List.replicate (if sh ≥ 4 then 5 else 1) []] : List (List (List TriPolyZ))).getD j []).length =
              if sh ≥ 4 then 5 else 1 := by
            intro j hj; interval_cases j <;> simp
          have hnb_pos : mIdx ≥ 1 → (if sh ≥ 4 then 5 else 1) = nb := by
            intro hm1; simp only [nb, useMarked, hm_idx]; by_cases h4 : 4 ≤ sh <;> simp [h4, hm1]
          cases mIdx with
          | zero => simp [nb, useMarked, hm_idx]
          | succ m' =>
            have hm'4 : m' < 4 := by omega
            have hll := hloc_len (groupMasks (shapeRadix sh) (shapeStart sh) pt) _ hinit_loc m' hm'4
            rw [hnb_pos (by omega)] at hll
            interval_cases m' <;> simp only [List.getD_cons_succ, List.getD_cons_zero, List.length_zipWith] <;>
              (rw [hfl, hll]; exact min_self nb)
      refine ih (accumCornerFast sh (shapeRadix sh) (shapeStart sh) aFast pt)
        (accumStep sh m 0 (8 - m) aOrig (cornerToOrig pt)) hstep_fl hstep_o1 hstep_o2 ?_
      intro k hk bIdx
      obtain ⟨htBd, hsBd, htEq, hsEq⟩ := hinv k hk bIdx
      -- (A) `tot` one-corner step
      have htot_step :
          BoundedDeg 8 ((((accumCornerFast sh (shapeRadix sh) (shapeStart sh) aFast pt).tot.getD mIdx []).getD bIdx []).getD k []) ∧
          triToPolyAB ((((accumCornerFast sh (shapeRadix sh) (shapeStart sh) aFast pt).tot.getD mIdx []).getD bIdx []).getD k []) =
            getBasisPoly (accumStep sh m 0 (8 - m) aOrig (cornerToOrig pt)).1 bIdx k := by
        by_cases hcs : pt.cs = 0
        · simp [accumCornerFast, accumStep, cornerToOrig, hcs, htBd, htEq]
        · have hsp := slotPolysSplit_false (shapeRadix sh) (shapeStart sh) pt
          set sp1 := slotPolysSplit (shapeRadix sh) (shapeStart sh) pt 0 false
          have hpow : ∀ (n : Nat) (p : TriPoly), BoundedDeg n p → n + m ≤ 8 →
              ∀ (kLen : Nat) (accT : List TriPoly) (origT : List PolyAB),
                (∀ j < kLen, BoundedDeg 8 (accT.getD j []) ∧ triToPolyAB (accT.getD j []) = origT.getD j []) →
                n + kLen ≤ 9 →
                ∀ j < kLen,
                  BoundedDeg 8 ((addTotTower pt.cs sp1.c kLen p accT).getD j []) ∧
                  triToPolyAB ((addTotTower pt.cs sp1.c kLen p accT).getD j []) =
                    (addTower origT (buildTotKTower sp1.c pt.cs 0 (kLen - 1) 0 (triToPolyAB p))).getD j [] := by
            intro n p hp hnm kLen
            induction kLen generalizing n p with
            | zero => intro _ _ _ _ j hj; omega
            | succ kLen ihk =>
              intro accT origT hacc hnk j hj
              have hp8 : BoundedDeg 8 p := ⟨by have := hp.1; omega, fun a ha => (hp.2 a ha).trans (by omega)⟩
              have h16p : ∀ a < p.length, (p.getD a []).length ≤ 16 := fun a ha => by have := hp8.2 a ha; omega
              have hsc : BoundedDeg 8 (scaleTri pt.cs p) ∧ triToPolyAB (scaleTri pt.cs p) = RankCert.scalePoly pt.cs (triToPolyAB p) :=
                ⟨boundedDeg_scaleTri pt.cs hp8, triToPolyAB_scaleTri pt.cs h16p⟩
              have hbt_shift : ∀ (rem k0 : Nat) (q : PolyAB),
                  buildTotKTower sp1.c pt.cs 0 rem k0 q = buildTotKTower sp1.c pt.cs 0 rem 0 q := by
                intro rem; induction rem with | zero => intros; simp [buildTotKTower] | succ rem ih => intros; simp [buildTotKTower, ih]
              cases j with
              | zero =>
                have h0 := hacc 0 (by omega)
                cases accT with
                | nil =>
                  simp only [addTotTower, List.getD_cons_zero]
                  refine ⟨hsc.1, ?_⟩
                  have ho0 : origT.getD 0 [] = [] := by have := h0.2; simp [triToPolyAB] at this; exact this.symm
                  cases origT with
                  | nil => cases kLen <;> simp [addTower, addList, buildTotKTower, hsc.2]
                  | cons o0 os =>
                    simp only [List.getD_cons_zero] at ho0; subst ho0
                    cases kLen <;> simp [addTower, addList, buildTotKTower, mergeAddPoly, mergeAddFuel, hsc.2]
                | cons a0 as =>
                  simp only [addTotTower, List.getD_cons_zero]
                  have h16a : ∀ a < a0.length, (a0.getD a []).length ≤ 16 := fun a ha => by have := h0.1.2 a ha; omega
                  have h16s : ∀ a < (scaleTri pt.cs p).length, ((scaleTri pt.cs p).getD a []).length ≤ 16 := fun a ha => by have := hsc.1.2 a ha; omega
                  refine ⟨boundedDeg_addTri h0.1 hsc.1, ?_⟩
                  rw [triToPolyAB_addTri h16a h16s, h0.2, hsc.2]
                  cases origT with
                  | nil => cases kLen <;> simp [addTower, addList, buildTotKTower, mergeAddPoly, mergeAddFuel]
                  | cons o0 os => cases kLen <;> simp [addTower, addList, buildTotKTower]
              | succ j' =>
                obtain ⟨hnp, hnt⟩ := triToPolyAB_mulTriFast (by omega : n ≤ 7) hp sp1.c.1 sp1.c.2.1 sp1.c.2.2
                have hrec := ihk (n + 1) (mulTriFast p sp1.c.1 sp1.c.2.1 sp1.c.2.2) hnp (by omega) accT.tail origT.tail
                  (fun i hi => by
                    have := hacc (i + 1) (by omega)
                    have ht1 : accT.tail.getD i [] = accT.getD (i + 1) [] := by cases accT <;> simp
                    have ht2 : origT.tail.getD i [] = origT.getD (i + 1) [] := by cases origT <;> simp
                    simpa [ht1, ht2] using this)
                  (by omega) j' (by omega)
                rw [hnt] at hrec
                cases accT with
                | nil =>
                  simp only [addTotTower, List.getD_cons_succ]
                  refine ⟨hrec.1, hrec.2.trans ?_⟩
                  cases kLen with
                  | zero => omega
                  | succ kL => cases origT <;> simp [addTower, addList, buildTotKTower, hbt_shift]
                | cons a0 as =>
                  simp only [addTotTower, List.getD_cons_succ]
                  refine ⟨hrec.1, hrec.2.trans ?_⟩
                  cases kLen with
                  | zero => omega
                  | succ kL => cases origT <;> simp [addTower, addList, buildTotKTower, hbt_shift]
          have hstepM : ∀ (ent pM : TriPoly),
              BoundedDeg m pM → triToPolyAB pM = powTri m sp1.f.1.1 sp1.f.1.2.1 sp1.f.1.2.2 [(0, 1)] →
              (m ≥ 1 → BoundedDeg (m - 1) ent ∧ triToPolyAB ent = powTri (m - 1) sp1.f.1.1 sp1.f.1.2.1 sp1.f.1.2.2 [(0, 1)]) →
              BoundedDeg 8 (((stepTotM sh pt.cs sp1 m ent pM (aFast.tot.getD mIdx [])).getD bIdx []).getD k []) ∧
              triToPolyAB (((stepTotM sh pt.cs sp1 m ent pM (aFast.tot.getD mIdx [])).getD bIdx []).getD k []) =
                getBasisPoly (addBasisTowers aOrig.1
                  ((buildBases useMarked m sp1.f.1 (sp1.s0.1, sp1.s1.1, sp1.s2.1, sp1.s3.1)).map
                    fun p0 => buildTotKTower sp1.c pt.cs 0 (8 - m) 0 p0)) bIdx k := by
            intro ent pM hpm_bd hpm_eq hent
            have hinv_b : ∀ b, ∀ j < 8 - m + 1, BoundedDeg 8 (((aFast.tot.getD mIdx []).getD b []).getD j []) ∧
                triToPolyAB (((aFast.tot.getD mIdx []).getD b []).getD j []) = (aOrig.1.getD b []).getD j [] :=
              fun b j hj => ⟨(hinv j (by omega) b).1, (hinv j (by omega) b).2.2.1⟩
            unfold stepTotM
            have hum_iff : (sh < 4 || m == 0) = !useMarked := by
              simp only [useMarked]; by_cases h4 : 4 ≤ sh <;> by_cases h1 : 1 ≤ m <;> simp [h4, h1] <;> omega
            rw [hum_iff]
            cases hum : useMarked
            · simp only [Bool.not_false, if_true, buildBases, List.map_cons, List.map_nil]
              have hnb1 : nb = 1 := by simp [nb, hum]
              have ho1' : aOrig.1.length = 1 := ho1.trans hnb1
              cases bIdx with
              | zero =>
                have hr := hpow m pM hpm_bd (by omega) (8 - m + 1) ((aFast.tot.getD mIdx []).getD 0 []) (aOrig.1.getD 0 [])
                  (hinv_b 0) (by omega) k (by omega)
                rw [hpm_eq] at hr
                refine ⟨hr.1, hr.2.trans ?_⟩
                unfold getBasisPoly addBasisTowers
                rw [addList_getD, if_pos (by omega), if_pos (by simp)]
                simp
              | succ b' =>
                have ho_none : (addBasisTowers aOrig.1 [buildTotKTower sp1.c pt.cs 0 (8 - m) 0 (powTri m sp1.f.1.1 sp1.f.1.2.1 sp1.f.1.2.2 [(0, 1)])]).getD (b' + 1) [] = [] := by
                  unfold addBasisTowers; rw [addList_getD, if_neg (by omega)]; simp
                simp [getBasisPoly, ho_none, triToPolyAB]
                exact ⟨by simp, by simp⟩
            · simp only [Bool.not_true, if_false, buildBases, List.map_cons, List.map_nil]
              have hm1 : m ≥ 1 := by simp only [useMarked, Bool.and_eq_true, decide_eq_true_eq] at hum; exact hum.2
              obtain ⟨he_bd, he_eq⟩ := hent hm1
              have hm_sub : m - 1 + 1 = m := by omega
              have hb1 := triToPolyAB_mulTriFast (by omega : m - 1 ≤ 7) he_bd sp1.s0.1.1 sp1.s0.1.2.1 sp1.s0.1.2.2
              have hb2 := triToPolyAB_mulTriFast (by omega : m - 1 ≤ 7) he_bd sp1.s1.1.1 sp1.s1.1.2.1 sp1.s1.1.2.2
              have hb3 := triToPolyAB_mulTriFast (by omega : m - 1 ≤ 7) he_bd sp1.s2.1.1 sp1.s2.1.2.1 sp1.s2.1.2.2
              have hb4 := triToPolyAB_mulTriFast (by omega : m - 1 ≤ 7) he_bd sp1.s3.1.1 sp1.s3.1.2.1 sp1.s3.1.2.2
              have hnb5 : nb = 5 := by simp [nb, hum]
              have ho5 : aOrig.1.length = 5 := ho1.trans hnb5
              by_cases hb5 : bIdx < 5
              · have hgb : ∀ (tws : List (List PolyAB)), tws.length = 5 →
                    getBasisPoly (addBasisTowers aOrig.1 tws) bIdx k = (addTower (aOrig.1.getD bIdx []) (tws.getD bIdx [])).getD k [] := by
                  intro tws htw; unfold getBasisPoly addBasisTowers
                  rw [addList_getD, if_pos (by omega), if_pos (by omega)]
                rw [hgb _ (by simp)]
                interval_cases bIdx
                · have hr := hpow m pM hpm_bd (by omega) (8 - m + 1) _ _ (hinv_b 0) (by omega) k (by omega)
                  rw [hpm_eq] at hr
                  simpa [powTri_succ, hm_sub] using hr
                · have hr := hpow m _ (hm_sub ▸ hb1.1) (by omega) (8 - m + 1) _ _ (hinv_b 1) (by omega) k (by omega)
                  rw [hb1.2, he_eq] at hr; simpa using hr
                · have hr := hpow m _ (hm_sub ▸ hb2.1) (by omega) (8 - m + 1) _ _ (hinv_b 2) (by omega) k (by omega)
                  rw [hb2.2, he_eq] at hr; simpa using hr
                · have hr := hpow m _ (hm_sub ▸ hb3.1) (by omega) (8 - m + 1) _ _ (hinv_b 3) (by omega) k (by omega)
                  rw [hb3.2, he_eq] at hr; simpa using hr
                · have hr := hpow m _ (hm_sub ▸ hb4.1) (by omega) (8 - m + 1) _ _ (hinv_b 4) (by omega) k (by omega)
                  rw [hb4.2, he_eq] at hr; simpa using hr
              · have hnone1 : ([addTotTower pt.cs sp1.c (8 - m + 1) pM ((aFast.tot.getD mIdx []).getD 0 []),
                    addTotTower pt.cs sp1.c (8 - m + 1) (mulTriFast ent sp1.s0.1.1 sp1.s0.1.2.1 sp1.s0.1.2.2) ((aFast.tot.getD mIdx []).getD 1 []),
                    addTotTower pt.cs sp1.c (8 - m + 1) (mulTriFast ent sp1.s1.1.1 sp1.s1.1.2.1 sp1.s1.1.2.2) ((aFast.tot.getD mIdx []).getD 2 []),
                    addTotTower pt.cs sp1.c (8 - m + 1) (mulTriFast ent sp1.s2.1.1 sp1.s2.1.2.1 sp1.s2.1.2.2) ((aFast.tot.getD mIdx []).getD 3 []),
                    addTotTower pt.cs sp1.c (8 - m + 1) (mulTriFast ent sp1.s3.1.1 sp1.s3.1.2.1 sp1.s3.1.2.2) ((aFast.tot.getD mIdx []).getD 4 [])]).getD bIdx [] = [] := by
                  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
                have hnone2 : (addBasisTowers aOrig.1 _).getD bIdx [] = [] := by
                  unfold addBasisTowers; rw [addList_getD, if_neg (by omega)]
                  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
                rw [hnone1, getBasisPoly, hnone2]
                exact ⟨⟨by simp, by simp⟩, rfl⟩
          have hp0 : BoundedDeg 0 ([[1]] : TriPoly) := ⟨by decide, fun a ha => by cases a <;> simp_all⟩
          have hp0_ab : triToPolyAB ([[1]] : TriPoly) = [(0, 1)] := rfl
          have hp1 := triToPolyAB_mulTriFast (by decide : 0 ≤ 7) hp0 sp1.f.1.1 sp1.f.1.2.1 sp1.f.1.2.2
          have hp2 := triToPolyAB_mulTriFast (by decide : 1 ≤ 7) hp1.1 sp1.f.1.1 sp1.f.1.2.1 sp1.f.1.2.2
          have hp3 := triToPolyAB_mulTriFast (by decide : 2 ≤ 7) hp2.1 sp1.f.1.1 sp1.f.1.2.1 sp1.f.1.2.2
          have hp4 := triToPolyAB_mulTriFast (by decide : 3 ≤ 7) hp3.1 sp1.f.1.1 sp1.f.1.2.1 sp1.f.1.2.2
          have hcs_ne : (pt.cs == 0) = false := beq_false_of_ne hcs
          unfold accumCornerFast accumStep; dsimp only
          simp only [cornerToOrig, hcs_ne, Bool.false_eq_true, if_false, hsp]
          by_cases hsh0 : sh = 0
          · have hm0 : mIdx = 0 := by have := hsh0_m hsh0; omega
            have hm_zero : m = 0 := by omega
            simp only [hsh0, beq_self_eq_true, if_true, hm0, List.getD_cons_zero]
            simpa [hm_zero, hm0] using hstepM [[1]] [[1]] (hm_zero ▸ hp0) (by simp [hm_zero, hp0_ab, powTri]) (by omega)
          · have hsh_ne : (sh == 0) = false := beq_false_of_ne hsh0
            simp only [hsh_ne, Bool.false_eq_true, if_false]
            have hmIdx4 : mIdx ≤ 4 := by omega
            interval_cases mIdx
            · have hm0 : m = 0 := by omega
              simpa [hm0] using hstepM [[1]] [[1]] (hm0 ▸ hp0) (by simp [hm0, hp0_ab, powTri]) (by omega)
            · have hm1 : m = 1 := by omega
              simpa [hm1] using hstepM [[1]] _ (hm1 ▸ hp1.1) (by rw [hm1, hp1.2, hp0_ab]; rfl) (fun _ => ⟨hp0, by simp [hm1, hp0_ab, powTri]⟩)
            · have hm2 : m = 2 := by omega
              simpa [hm2] using hstepM _ _ (hm2 ▸ hp2.1) (by rw [hm2, hp2.2, hp1.2, hp0_ab]; rfl) (fun _ => ⟨hp1.1, by rw [hm2, hp1.2, hp0_ab]; rfl⟩)
            · have hm3 : m = 3 := by omega
              simpa [hm3] using hstepM _ _ (hm3 ▸ hp3.1) (by rw [hm3, hp3.2, hp2.2, hp1.2, hp0_ab]; rfl) (fun _ => ⟨hp2.1, by rw [hm3, hp2.2, hp1.2, hp0_ab]; rfl⟩)
            · have hm4' : m = 4 := by omega
              simpa [hm4'] using hstepM _ _ (hm4' ▸ hp4.1) (by rw [hm4', hp4.2, hp3.2, hp2.2, hp1.2, hp0_ab]; rfl) (fun _ => ⟨hp3.1, by rw [hm4', hp3.2, hp2.2, hp1.2, hp0_ab]; rfl⟩)
      -- (B) `shf` one-corner step
      have hshf_step :
          BoundedBinsDeg 8 ((((accumCornerFast sh (shapeRadix sh) (shapeStart sh) aFast pt).shf.getD mIdx []).getD bIdx []).getD k []) ∧
          triBinsToPolyAB ((((accumCornerFast sh (shapeRadix sh) (shapeStart sh) aFast pt).shf.getD mIdx []).getD bIdx []).getD k []) =
            getBasisPoly (accumStep sh m 0 (8 - m) aOrig (cornerToOrig pt)).2 bIdx k := by
        by_cases hcf_empty : pt.cf12.isEmpty = true
        · have hnil : pt.cf12 = [] := List.isEmpty_iff.mp hcf_empty
          have hcf0 : evalCf pt.cf12 = 0 := by simp [hnil, evalCf]
          simp [accumCornerFast, accumStep, cornerToOrig, hcf_empty, hcf0, hsBd, hsEq]
        · have hcf_ne : pt.cf12.isEmpty = false := by cases h : pt.cf12.isEmpty <;> simp_all
          have hkHi_ne : (8 - m == 0) = false := beq_false_of_ne (by omega)
          -- Helper: `buildShfMaskKTower` entry at `k`
          have hshf_tw : ∀ (c : Int × Int × Int) (sgn : Int) (hsgn : sgn ≠ 0) (kLen k0 : Nat) (p : PolyAB),
              SortedNZ p →
              ∀ j < kLen,
                let out := (buildShfMaskKTower c sgn m 0 (kLen - 1) k0 p).getD j []
                SortedNZ out ∧
                ∀ ab, polyCoeff out ab =
                  if k0 + j = 0 then 0
                  else if ab / 16 + ab % 16 < k0 + j + m then
                    sgn * polyCoeff (powTri j c.1 c.2.1 c.2.2 p) ab
                  else 0 := by
            intro c sgn hsgn kLen
            induction kLen with
            | zero => intro _ _ _ j hj; omega
            | succ kLen ihk =>
              intro k0 p hp j hj
              cases j with
              | zero =>
                cases kLen with
                | zero =>
                  simp only [buildShfMaskKTower, Nat.zero_le, if_true, List.getD_cons_zero, Nat.add_zero]
                  by_cases hk0 : k0 = 0
                  · subst hk0; exact ⟨⟨List.Pairwise.nil, by simp⟩, fun _ => by simp [polyCoeff]⟩
                  · have hne : (k0 == 0) = false := beq_false_of_ne hk0
                    simp only [hne, Bool.false_eq_true, if_false, hk0, powTri]
                    exact filterActiveAB_spec (k0 + m) sgn hsgn hp
                | succ kL =>
                  simp only [buildShfMaskKTower, Nat.zero_le, if_true, List.getD_cons_zero, Nat.add_zero]
                  by_cases hk0 : k0 = 0
                  · subst hk0; exact ⟨⟨List.Pairwise.nil, by simp⟩, fun _ => by simp [polyCoeff]⟩
                  · have hne : (k0 == 0) = false := beq_false_of_ne hk0
                    simp only [hne, Bool.false_eq_true, if_false, hk0, powTri]
                    exact filterActiveAB_spec (k0 + m) sgn hsgn hp
              | succ j' =>
                cases kLen with
                | zero => omega
                | succ kL =>
                  have hm1 := mulTri_spec hp c.1 c.2.1 c.2.2
                  have hrec := ihk (k0 + 1) (mulTri p c.1 c.2.1 c.2.2) hm1.1 j' (by omega)
                  simp only [buildShfMaskKTower, Nat.zero_le, if_true, List.getD_cons_succ, powTri]
                  simpa [show k0 + (j' + 1) = k0 + 1 + j' by omega] using hrec
          -- Case 1: `m = 0` (`mIdx = 0`)
          by_cases hm0 : m = 0
          · have hmIdx0 : mIdx = 0 := by omega
            have hshf_fast0 :
                ((accumCornerFast sh (shapeRadix sh) (shapeStart sh) aFast pt).shf.getD mIdx []) =
                [addShfTower0 pt.cf12 (slotPolysSplit (shapeRadix sh) (shapeStart sh) pt 0 true).c 9 0 [[1]]
                  ((aFast.shf.getD 0 []).getD 0 [])] := by
              unfold accumCornerFast; dsimp only; rw [hcf_ne, if_false, hmIdx0]
              split_ifs <;> rfl
            rw [hshf_fast0]
            have hnb1 : nb = 1 := by simp [nb, useMarked, hm0]
            have ho2_1 : aOrig.2.length = 1 := ho2.trans hnb1
            cases bIdx with
            | succ b' =>
              have hnone : getBasisPoly (accumStep sh m 0 (8 - m) aOrig (cornerToOrig pt)).2 (b' + 1) k = [] := by
                unfold getBasisPoly
                have : (accumStep sh m 0 (8 - m) aOrig (cornerToOrig pt)).2.length = 1 := hstep_o2.trans hnb1
                simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
              rw [hnone]; simp [triBinsToPolyAB]; exact ⟨by simp, by simp⟩
            | zero =>
              set sp0 := slotPolysSplit (shapeRadix sh) (shapeStart sh) pt 0 true
              have hpow0 : ∀ (n : Nat) (p : TriPoly), BoundedDeg n p →
                  ∀ (kLen k0 : Nat) (accB : List TriBins),
                    (∀ j < kLen, BoundedBinsDeg 8 (accB.getD j [])) → n + kLen ≤ 9 →
                    ∀ j < kLen,
                      BoundedBinsDeg 8 ((addShfTower0 pt.cf12 sp0.c kLen k0 p accB).getD j []) ∧
                      ∀ a b, evalBins (triBinsGet ((addShfTower0 pt.cf12 sp0.c kLen k0 p accB).getD j []) a b) =
                        evalBins (triBinsGet (accB.getD j []) a b) +
                        (if k0 + j = 0 then 0
                         else if a + b < k0 + j then
                           polyCoeff (powTri j sp0.c.1 sp0.c.2.1 sp0.c.2.2 (triToPolyAB p)) (16 * a + b) * evalCf pt.cf12
                         else 0) := by
                intro n p hp kLen
                induction kLen generalizing n p with
                | zero => intro _ _ _ _ j hj; omega
                | succ kLen ihk =>
                  intro k0 accB hacc hnk j hj
                  have hp8 : BoundedDeg 8 p := ⟨by have := hp.1; omega, fun a ha => (hp.2 a ha).trans (by omega)⟩
                  have h16p : ∀ a < p.length, (p.getD a []).length ≤ 16 := fun a ha => by have := hp8.2 a ha; omega
                  cases k0 with
                  | zero =>
                    cases j with
                    | zero =>
                      cases accB with
                      | nil =>
                        simp only [addShfTower0, List.getD_cons_zero, List.getD_nil, Nat.add_zero, if_true, add_zero]
                        exact ⟨⟨by simp, by simp⟩, fun _ _ => rfl⟩
                      | cons a0 as =>
                        simp only [addShfTower0, List.getD_cons_zero, Nat.add_zero, if_true, add_zero]
                        exact ⟨hacc 0 (by omega), fun _ _ => rfl⟩
                    | succ j' =>
                      obtain ⟨hnp, hnt⟩ := triToPolyAB_mulTriFast (by omega : n ≤ 7) hp sp0.c.1 sp0.c.2.1 sp0.c.2.2
                      have hrec := ihk (n + 1) _ hnp 1 accB.tail
                        (fun i hi => by have := hacc (i + 1) (by omega); cases accB <;> simpa using this)
                        (by omega) j' (by omega)
                      rw [hnt] at hrec
                      cases accB <;> simpa [addShfTower0, powTri, show 0 + (j' + 1) = 1 + j' by omega] using hrec
                  | succ k0' =>
                    cases j with
                    | zero =>
                      obtain ⟨ht_bd, ht_get⟩ := truncateTri_spec (k0' + 1) hp8
                      cases accB with
                      | nil =>
                        obtain ⟨hc_bd, hc_ev⟩ := evalBins_addTriConvolve 0 pt.cf12 ⟨by simp, by simp⟩ ht_bd
                        refine ⟨hc_bd, fun a b => ?_⟩
                        simp only [addShfTower0, List.getD_cons_zero, List.getD_nil, Nat.add_zero,
                          show k0' + 1 ≠ 0 by omega, if_false, powTri]
                        rw [hc_ev a b, ht_get a b, pow_zero, mul_one]
                        split_ifs with hlt
                        · have hb16 : b < 16 := by have := hp8.2 a; by_cases ha : a < p.length <;> omega
                          rw [polyCoeff_triToPolyAB_simple p h16p (16 * a + b), show (16 * a + b) / 16 = a by omega, show (16 * a + b) % 16 = b by omega]
                        · simp
                      | cons a0 as =>
                        obtain ⟨hc_bd, hc_ev⟩ := evalBins_addTriConvolve 0 pt.cf12 (hacc 0 (by omega)) ht_bd
                        refine ⟨hc_bd, fun a b => ?_⟩
                        simp only [addShfTower0, List.getD_cons_zero, Nat.add_zero, show k0' + 1 ≠ 0 by omega, if_false, powTri]
                        rw [hc_ev a b, ht_get a b, pow_zero, mul_one]
                        split_ifs with hlt
                        · have hb16 : b < 16 := by omega
                          rw [polyCoeff_triToPolyAB_simple p h16p (16 * a + b), show (16 * a + b) / 16 = a by omega, show (16 * a + b) % 16 = b by omega]
                        · simp
                    | succ j' =>
                      obtain ⟨hnp, hnt⟩ := triToPolyAB_mulTriFast (by omega : n ≤ 7) hp sp0.c.1 sp0.c.2.1 sp0.c.2.2
                      have hrec := ihk (n + 1) _ hnp (k0' + 2) accB.tail
                        (fun i hi => by have := hacc (i + 1) (by omega); cases accB <;> simpa using this)
                        (by omega) j' (by omega)
                      rw [hnt] at hrec
                      cases accB <;> simpa [addShfTower0, powTri, show k0' + 1 + (j' + 1) = k0' + 2 + j' by omega] using hrec
              have hp0 : BoundedDeg 0 ([[1]] : TriPoly) := ⟨by decide, fun a ha => by cases a <;> simp_all⟩
              obtain ⟨hres_bd, hres_ev⟩ := hpow0 0 [[1]] hp0 9 0 ((aFast.shf.getD 0 []).getD 0 [])
                (fun j hj => (hinv j (by omega) 0).2.1) (by omega) k (by omega)
              refine ⟨by simpa using hres_bd, ?_⟩
              -- Compare with `accumStep` at `m = 0`
              have h16_res : ∀ a < ((addShfTower0 pt.cf12 sp0.c 9 0 [[1]] ((aFast.shf.getD 0 []).getD 0 [])).getD k []).length,
                  (((addShfTower0 pt.cf12 sp0.c 9 0 [[1]] ((aFast.shf.getD 0 []).getD 0 [])).getD k []).getD a []).length ≤ 16 :=
                fun a ha => by have := hres_bd.2 a ha; omega
              have h16_old : ∀ a < (((aFast.shf.getD 0 []).getD 0 []).getD k []).length,
                  ((((aFast.shf.getD 0 []).getD 0 []).getD k []).getD a []).length ≤ 16 :=
                fun a ha => by have := (hmIdx0 ▸ hsBd).2 a ha; omega
              have horig_snz : SortedNZ (getBasisPoly aOrig.2 0 k) := by
                rw [← hsEq]; exact (triBinsToPolyAB_spec _ (fun a ha => by have := hsBd.2 a ha; omega)).1
              have hsp_true := slotPolysSplit_true (shapeRadix sh) (shapeStart sh) pt 0
              unfold accumStep; dsimp only
              simp only [cornerToOrig, hkHi_ne, Bool.or_false]
              by_cases hcf0 : evalCf pt.cf12 = 0
              · simp only [hcf0, beq_self_eq_true, if_true]
                refine sortedNZ_ext (triBinsToPolyAB_spec _ h16_res).1 horig_snz fun ab => ?_
                rw [polyCoeff_triBinsToPolyAB_simple _ h16_res ab, hres_ev (ab / 16) (ab % 16), hcf0,
                    mul_zero, ite_self, add_zero, ← polyCoeff_triBinsToPolyAB_simple _ h16_old ab, ← hmIdx0, hsEq]
              · have hcf_ne' : (evalCf pt.cf12 == 0) = false := beq_false_of_ne hcf0
                simp only [hcf_ne', Bool.false_eq_true, if_false, hm0, beq_self_eq_true, Bool.or_true,
                  if_true, List.foldl_cons, List.foldl_nil, hsp_true, maskSign, buildBases,
                  show (decide (4 ≤ sh) && decide (1 ≤ 0)) = false by simp, Bool.not_false, powTri,
                  List.map_cons, List.map_nil]
                have htw_spec := hshf_tw sp0.c 1 (by decide) 9 0 [(0, 1)]
                  ⟨List.Pairwise.singleton _, fun x hx => by rcases List.mem_singleton.mp hx with rfl; decide⟩ k (by omega)
                have hadd_nil : (addTower (List.replicate 9 []) (buildShfMaskKTower sp0.c 1 0 0 8 0 [(0, 1)])).getD k [] =
                    (buildShfMaskKTower sp0.c 1 0 0 8 0 [(0, 1)]).getD k [] := by
                  unfold addTower; rw [addList_getD]
                  split_ifs with h1 h2
                  · simp [List.getD_eq_getElem?_getD, List.getElem?_replicate, h1, mergeAddPoly, mergeAddFuel]
                  · have : k < (buildShfMaskKTower sp0.c 1 0 0 8 0 [(0, 1)]).length := by
                      clear h1 h2; revert k; have : ∀ (rem k0 : Nat) (q : PolyAB), (buildShfMaskKTower sp0.c 1 0 0 rem k0 q).length = rem + 1 := by
                        intro rem; induction rem with | zero => intros; simp [buildShfMaskKTower] | succ rem ih => intros; simp [buildShfMaskKTower, ih]
                      rw [this]; omega
                    omega
                  · rfl
                have hsc_spec := scalePoly_spec (evalCf pt.cf12) htw_spec.1
                have hm_spec := mergeAddPoly_spec horig_snz hsc_spec.1
                have hgb_eq : getBasisPoly (addBasisTowers aOrig.2 [[(buildShfMaskKTower sp0.c 1 0 0 8 0 [(0, 1)])].map
                    (fun tw => tw.map (RankCert.scalePoly (evalCf pt.cf12))) |>.headD []]) 0 k =
                    mergeAddPoly (getBasisPoly aOrig.2 0 k) (RankCert.scalePoly (evalCf pt.cf12) ((buildShfMaskKTower sp0.c 1 0 0 8 0 [(0, 1)]).getD k [])) := by
                  unfold getBasisPoly addBasisTowers addTower
                  rw [addList_getD, if_pos (by omega), if_pos (by simp)]
                  simp only [List.getD_cons_zero, List.headD_cons]
                  rw [addList_getD]
                  have hlt_tw : k < (buildShfMaskKTower sp0.c 1 0 0 8 0 [(0, 1)]).length := by
                    have : ∀ (rem k0 : Nat) (q : PolyAB), (buildShfMaskKTower sp0.c 1 0 0 rem k0 q).length = rem + 1 := by
                      intro rem; induction rem with | zero => intros; simp [buildShfMaskKTower] | succ rem ih => intros; simp [buildShfMaskKTower, ih]
                    rw [this]; omega
                  by_cases hkl : k < (aOrig.2.getD 0 []).length
                  · rw [if_pos hkl, if_pos (by simp [hlt_tw]), List.getD_eq_getElem?_getD, List.getElem?_map,
                        List.getElem?_eq_getElem hlt_tw]; simp [List.getD_eq_getElem?_getD, hlt_tw]
                  · rw [if_neg hkl, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hlt_tw]
                    have hnil_orig : (aOrig.2.getD 0 []).getD k [] = [] := by
                      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
                    simp [hnil_orig, mergeAddPoly, mergeAddFuel, List.getD_eq_getElem?_getD, hlt_tw]
                -- Rewrite `addBasisTowers [List.replicate 9 []] [...]` using `hadd_nil`
                have hadd_rep : getBasisPoly (addBasisTowers aOrig.2
                    ((addBasisTowers [List.replicate 9 []] [buildShfMaskKTower sp0.c 1 0 0 8 0 [(0, 1)]]).map
                      fun tw => tw.map (RankCert.scalePoly (evalCf pt.cf12)))) 0 k =
                    mergeAddPoly (getBasisPoly aOrig.2 0 k) (RankCert.scalePoly (evalCf pt.cf12) ((buildShfMaskKTower sp0.c 1 0 0 8 0 [(0, 1)]).getD k [])) := by
                  have hlt_tw : k < (buildShfMaskKTower sp0.c 1 0 0 8 0 [(0, 1)]).length := by
                    have : ∀ (rem k0 : Nat) (q : PolyAB), (buildShfMaskKTower sp0.c 1 0 0 rem k0 q).length = rem + 1 := by
                      intro rem; induction rem with | zero => intros; simp [buildShfMaskKTower] | succ rem ih => intros; simp [buildShfMaskKTower, ih]
                    rw [this]; omega
                  have hlt_add : k < (addTower (List.replicate 9 []) (buildShfMaskKTower sp0.c 1 0 0 8 0 [(0, 1)])).length := by
                    rw [addTower, addList_length]; simp; omega
                  unfold getBasisPoly addBasisTowers addTower
                  rw [addList_getD, if_pos (by omega), if_pos (by simp)]
                  simp only [List.getD_cons_zero, addList, List.map_cons, List.map_nil]
                  rw [addList_getD]
                  by_cases hkl : k < (aOrig.2.getD 0 []).length
                  · rw [if_pos hkl, if_pos (by simp [hlt_add]), List.getD_eq_getElem?_getD, List.getElem?_map,
                        List.getElem?_eq_getElem hlt_add]
                    simpa [List.getD_eq_getElem?_getD, hlt_add, addTower] using congrArg (mergeAddPoly ((aOrig.2.getD 0 []).getD k [])) (congrArg (RankCert.scalePoly (evalCf pt.cf12)) hadd_nil)
                  · rw [if_neg hkl, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hlt_add]
                    have hnil_orig : (aOrig.2.getD 0 []).getD k [] = [] := by
                      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
                    simpa [hnil_orig, mergeAddPoly, mergeAddFuel, List.getD_eq_getElem?_getD, hlt_add, addTower] using congrArg (RankCert.scalePoly (evalCf pt.cf12)) hadd_nil
                rw [show List.replicate 1 (List.replicate (8 + 1 - 0) ([] : PolyAB)) = [List.replicate 9 []] by rfl, hadd_rep]
                refine sortedNZ_ext (triBinsToPolyAB_spec _ h16_res).1 hm_spec.1 fun ab => ?_
                rw [polyCoeff_triBinsToPolyAB_simple _ h16_res ab, hres_ev (ab / 16) (ab % 16),
                    hm_spec.2 ab, hsc_spec.2 ab, htw_spec.2 ab,
                    ← polyCoeff_triBinsToPolyAB_simple _ h16_old ab, ← hmIdx0, hsEq]
                have hab_re : 16 * (ab / 16) + ab % 16 = ab := by omega
                simp only [Nat.zero_add, hm0, Nat.add_zero, one_mul, hab_re, show triToPolyAB ([[1]] : TriPoly) = [(0, 1)] by rfl]
                split_ifs <;> ring
          -- Case 2: `1 ≤ m ≤ 4` (`sh ≠ 0`)
          · have hsh0 : sh ≠ 0 := fun h => hm0 (hsh0_m h)
            have hsh_ne : (sh == 0) = false := beq_false_of_ne hsh0
            have hm_ne : (m == 0) = false := beq_false_of_ne hm0
            have hm1 : 1 ≤ m := by omega
            -- Define scalar value of a single `SplitPolys` `sp` at `(m, bIdx, k, ab)`
            let baseOrig (sp : SplitPolys) : List PolyAB :=
              buildBases useMarked m (evalSplit sp.f) (evalSplit sp.s0, evalSplit sp.s1, evalSplit sp.s2, evalSplit sp.s3)
            let towerPoly (sp : SplitPolys) (b j : Nat) : PolyAB :=
              powTri j sp.c.1 sp.c.2.1 sp.c.2.2 ((baseOrig sp).getD b [])
            have hbase_snz (sp : SplitPolys) (b : Nat) : SortedNZ ((baseOrig sp).getD b []) := by
              have hpow_snz : ∀ (n : Nat) (q : PolyAB) (c : Int × Int × Int), SortedNZ q → SortedNZ (powTri n c.1 c.2.1 c.2.2 q) := by
                intro n; induction n with
                | zero => intros _ _ h; exact h
                | succ n ihn => intro q c hq; exact ihn _ c (mulTri_spec hq c.1 c.2.1 c.2.2).1
              have h1 : SortedNZ ([(0, 1)] : PolyAB) := ⟨List.Pairwise.singleton _, fun x hx => by rcases List.mem_singleton.mp hx with rfl; decide⟩
              unfold baseOrig buildBases; split_ifs
              · cases b with
                | zero => exact hpow_snz m [(0, 1)] _ h1
                | succ _ => exact ⟨List.Pairwise.nil, by simp⟩
              · have he := hpow_snz (m - 1) [(0, 1)] _ h1
                rcases b with _ | _ | _ | _ | _ | _ <;> simp only [List.getD_cons_zero, List.getD_cons_succ, List.getD_nil]
                · exact (mulTri_spec he _ _ _).1
                · exact (mulTri_spec he _ _ _).1
                · exact (mulTri_spec he _ _ _).1
                · exact (mulTri_spec he _ _ _).1
                · exact (mulTri_spec he _ _ _).1
                · exact ⟨List.Pairwise.nil, by simp⟩
            -- `addShfTowerZ` specification
            have haddZ : ∀ (w : Int) (sp : SplitPolys) (n : Nat) (pz : TriPolyZ) (pOrig : PolyAB),
                BoundedDegZ n pz → SortedNZ pOrig → (∀ ab, evalTriZ pz (ab / 16) (ab % 16) = polyCoeff pOrig ab) →
                ∀ (kLen k0 : Nat) (accZ : List TriPolyZ),
                  (∀ j < kLen, BoundedDegZ 8 (accZ.getD j [])) → n + kLen ≤ 9 →
                  ∀ j < kLen,
                    BoundedDegZ 8 ((addShfTowerZ w sp.c kLen k0 pz accZ).getD j []) ∧
                    ∀ ab, evalTriZ ((addShfTowerZ w sp.c kLen k0 pz accZ).getD j []) (ab / 16) (ab % 16) =
                      evalTriZ (accZ.getD j []) (ab / 16) (ab % 16) +
                      (if k0 + j = 0 then 0 else w * polyCoeff (powTri j sp.c.1 sp.c.2.1 sp.c.2.2 pOrig) ab) := by
              intro w sp n pz pOrig hpz hso heq kLen
              induction kLen generalizing n pz pOrig with
              | zero => intro _ _ _ _ j hj; omega
              | succ kLen ihk =>
                intro k0 accZ hacc hnk j hj
                have hpz8 : BoundedDegZ 8 pz := fun q hq =>
                  ⟨by have := (hpz q hq).1; omega, fun a ha => ((hpz q hq).2 a ha).trans (by omega)⟩
                cases k0 with
                | zero =>
                  cases j with
                  | zero =>
                    cases accZ with
                    | nil =>
                      simp only [addShfTowerZ, List.getD_cons_zero, List.getD_nil, Nat.add_zero, if_true, add_zero]
                      exact ⟨fun _ h => by cases h, fun _ => rfl⟩
                    | cons a0 as =>
                      simp only [addShfTowerZ, List.getD_cons_zero, Nat.add_zero, if_true, add_zero]
                      exact ⟨hacc 0 (by omega), fun _ => rfl⟩
                  | succ j' =>
                    obtain ⟨hnb, hns, hne⟩ := evalTriZ_mulTriZConst (by omega : n ≤ 7) hpz sp.c hso heq
                    have hrec := ihk (n + 1) _ _ hnb hns hne 1 accZ.tail
                      (fun i hi => by have := hacc (i + 1) (by omega); cases accZ <;> simpa using this)
                      (by omega) j' (by omega)
                    cases accZ <;> simpa [addShfTowerZ, powTri, show 0 + (j' + 1) = 1 + j' by omega] using hrec
                | succ k0' =>
                  cases j with
                  | zero =>
                    cases accZ with
                    | nil =>
                      simp only [addShfTowerZ, List.getD_cons_zero, List.getD_nil, Nat.add_zero, show k0' + 1 ≠ 0 by omega, if_false, powTri]
                      exact ⟨boundedDegZ_scaleTriZ w hpz8, fun ab => by rw [evalTriZ_scaleTriZ, heq ab]; simp [evalTriZ, evalTriZGo]⟩
                    | cons a0 as =>
                      simp only [addShfTowerZ, List.getD_cons_zero, Nat.add_zero, show k0' + 1 ≠ 0 by omega, if_false, powTri]
                      exact ⟨boundedDegZ_addTriZ (hacc 0 (by omega)) (boundedDegZ_scaleTriZ w hpz8),
                        fun ab => by rw [evalTriZ_addTriZ, evalTriZ_scaleTriZ, heq ab]⟩
                  | succ j' =>
                    obtain ⟨hnb, hns, hne⟩ := evalTriZ_mulTriZConst (by omega : n ≤ 7) hpz sp.c hso heq
                    have hrec := ihk (n + 1) _ _ hnb hns hne (k0' + 2) accZ.tail
                      (fun i hi => by have := hacc (i + 1) (by omega); cases accZ <;> simpa using this)
                      (by omega) j' (by omega)
                    cases accZ <;> simpa [addShfTowerZ, powTri, show k0' + 1 + (j' + 1) = k0' + 2 + j' by omega] using hrec
            -- `stepLocM` + fold over `grps` specification (for `b < nb`)
            have hloc_spec : ∀ (gs : List (Int × SplitPolys)) (loc0 : List (List (List TriPolyZ))),
                (∀ b < nb, ∀ j, j ≤ 8 - m → BoundedDegZ 8 (((loc0.getD (m - 1) []).getD b []).getD j [])) →
                let loc1 := gs.foldl (fun l (w, sp) =>
                  let e0 : TriPolyZ := [[[1]]]
                  let e1 := mulTriZ e0 sp.f.1 sp.f.2
                  let e2 := mulTriZ e1 sp.f.1 sp.f.2
                  let e3 := mulTriZ e2 sp.f.1 sp.f.2
                  let e4 := mulTriZ e3 sp.f.1 sp.f.2
                  [stepLocM sh w sp 1 e0 e1 (l.getD 0 []),
                   stepLocM sh w sp 2 e1 e2 (l.getD 1 []),
                   stepLocM sh w sp 3 e2 e3 (l.getD 2 []),
                   stepLocM sh w sp 4 e3 e4 (l.getD 3 [])]) loc0
                (∀ b < nb, ∀ j, j ≤ 8 - m → BoundedDegZ 8 (((loc1.getD (m - 1) []).getD b []).getD j [])) ∧
                ∀ b < nb, ∀ j, j ≤ 8 - m → ∀ ab,
                  evalTriZ (((loc1.getD (m - 1) []).getD b []).getD j []) (ab / 16) (ab % 16) =
                    evalTriZ (((loc0.getD (m - 1) []).getD b []).getD j []) (ab / 16) (ab % 16) +
                    if j = 0 then 0
                    else gs.foldl (fun s p => s + p.1 * polyCoeff (towerPoly p.2 b j) ab) 0 := by
              intro gs; induction gs with
              | nil => intro loc0 hl0; exact ⟨hl0, fun _ _ _ _ _ => by simp⟩
              | cons wsp gs' ihg =>
                intro loc0 hl0
                rcases wsp with ⟨w, sp⟩
                have he0_bd : BoundedDegZ 0 ([[[1]]] : TriPolyZ) := fun q hq => by
                  rcases List.mem_singleton.mp hq with rfl; exact ⟨by decide, fun a ha => by cases a <;> simp_all⟩
                have he0_snz : SortedNZ ([(0, 1)] : PolyAB) := ⟨List.Pairwise.singleton _, fun x hx => by rcases List.mem_singleton.mp hx with rfl; decide⟩
                have he0_ev : ∀ ab, evalTriZ ([[[1]]] : TriPolyZ) (ab / 16) (ab % 16) = polyCoeff [(0, 1)] ab := by
                  intro ab; rw [evalTriZ_cons, show evalTriZ [] (ab / 16) (ab % 16) = 0 by rfl, mul_zero, add_zero]
                  have := polyCoeff_triToPolyAB_simple ([[1]] : TriPoly) (fun a ha => by cases a <;> simp_all) ab
                  simpa [show triToPolyAB ([[1]] : TriPoly) = [(0, 1)] by rfl] using this.symm
                have he1 := evalTriZ_mulTriZ (by decide : 0 ≤ 7) he0_bd sp.f.1 sp.f.2 he0_snz he0_ev
                have he2 := evalTriZ_mulTriZ (by decide : 1 ≤ 7) he1.1 sp.f.1 sp.f.2 he1.2.1 he1.2.2
                have he3 := evalTriZ_mulTriZ (by decide : 2 ≤ 7) he2.1 sp.f.1 sp.f.2 he2.2.1 he2.2.2
                have he4 := evalTriZ_mulTriZ (by decide : 3 ≤ 7) he3.1 sp.f.1 sp.f.2 he3.2.1 he3.2.2
                have hstep1 : ∀ (ent eM : TriPolyZ) (pEnt pM : PolyAB),
                    BoundedDegZ m eM → SortedNZ pM → (∀ ab, evalTriZ eM (ab / 16) (ab % 16) = polyCoeff pM ab) →
                    pM = powTri m (evalSplit sp.f).1 (evalSplit sp.f).2.1 (evalSplit sp.f).2.2 [(0, 1)] →
                    BoundedDegZ (m - 1) ent → SortedNZ pEnt → (∀ ab, evalTriZ ent (ab / 16) (ab % 16) = polyCoeff pEnt ab) →
                    pEnt = powTri (m - 1) (evalSplit sp.f).1 (evalSplit sp.f).2.1 (evalSplit sp.f).2.2 [(0, 1)] →
                    (∀ b < nb, ∀ j, j ≤ 8 - m → BoundedDegZ 8 (((stepLocM sh w sp m ent eM (loc0.getD (m - 1) [])).getD b []).getD j [])) ∧
                    ∀ b < nb, ∀ j, j ≤ 8 - m → ∀ ab,
                      evalTriZ (((stepLocM sh w sp m ent eM (loc0.getD (m - 1) [])).getD b []).getD j []) (ab / 16) (ab % 16) =
                        evalTriZ (((loc0.getD (m - 1) []).getD b []).getD j []) (ab / 16) (ab % 16) +
                        if j = 0 then 0 else w * polyCoeff (towerPoly sp b j) ab := by
                  intro ent eM pEnt pM hm_bd hm_snz hm_ev hpm_eq he_bd he_snz he_ev hpe_eq
                  have hlt4 : (sh < 4) = !useMarked := by simp only [useMarked, hm1, decide_true, Bool.and_true]; by_cases h : 4 ≤ sh <;> simp [h] <;> omega
                  unfold stepLocM; rw [hlt4]
                  cases hum : useMarked
                  · simp only [Bool.not_false, if_true]
                    have hnb1 : nb = 1 := by simp [nb, hum]
                    refine ⟨fun b hb j hj => ?_, fun b hb j hj ab => ?_⟩
                    · have hb0 : b = 0 := by omega
                      subst hb0
                      exact (haddZ w sp m eM pM hm_bd hm_snz hm_ev (8 - m + 1) 0 _ (fun i hi => hl0 0 hb i (by omega)) (by omega) j (by omega)).1
                    · have hb0 : b = 0 := by omega
                      subst hb0
                      have hr := (haddZ w sp m eM pM hm_bd hm_snz hm_ev (8 - m + 1) 0 _ (fun i hi => hl0 0 hb i (by omega)) (by omega) j (by omega)).2 ab
                      simpa [towerPoly, baseOrig, buildBases, hum, hpm_eq] using hr
                  · simp only [Bool.not_true, if_false]
                    have hnb5 : nb = 5 := by simp [nb, hum]
                    have hm_sub : m - 1 + 1 = m := by omega
                    have hb1 := evalTriZ_mulTriZ (by omega : m - 1 ≤ 7) he_bd sp.s0.1 sp.s0.2 he_snz he_ev
                    have hb2 := evalTriZ_mulTriZ (by omega : m - 1 ≤ 7) he_bd sp.s1.1 sp.s1.2 he_snz he_ev
                    have hb3 := evalTriZ_mulTriZ (by omega : m - 1 ≤ 7) he_bd sp.s2.1 sp.s2.2 he_snz he_ev
                    have hb4 := evalTriZ_mulTriZ (by omega : m - 1 ≤ 7) he_bd sp.s3.1 sp.s3.2 he_snz he_ev
                    refine ⟨fun b hb j hj => ?_, fun b hb j hj ab => ?_⟩
                    · have hb5 : b < 5 := by omega
                      interval_cases b
                      · exact (haddZ w sp m eM pM hm_bd hm_snz hm_ev (8 - m + 1) 0 _ (fun i hi => hl0 0 hb i (by omega)) (by omega) j (by omega)).1
                      · exact (haddZ w sp m _ _ (hm_sub ▸ hb1.1) hb1.2.1 hb1.2.2 (8 - m + 1) 0 _ (fun i hi => hl0 1 hb i (by omega)) (by omega) j (by omega)).1
                      · exact (haddZ w sp m _ _ (hm_sub ▸ hb2.1) hb2.2.1 hb2.2.2 (8 - m + 1) 0 _ (fun i hi => hl0 2 hb i (by omega)) (by omega) j (by omega)).1
                      · exact (haddZ w sp m _ _ (hm_sub ▸ hb3.1) hb3.2.1 hb3.2.2 (8 - m + 1) 0 _ (fun i hi => hl0 3 hb i (by omega)) (by omega) j (by omega)).1
                      · exact (haddZ w sp m _ _ (hm_sub ▸ hb4.1) hb4.2.1 hb4.2.2 (8 - m + 1) 0 _ (fun i hi => hl0 4 hb i (by omega)) (by omega) j (by omega)).1
                    · have hb5 : b < 5 := by omega
                      interval_cases b
                      · have hr := (haddZ w sp m eM pM hm_bd hm_snz hm_ev (8 - m + 1) 0 _ (fun i hi => hl0 0 hb i (by omega)) (by omega) j (by omega)).2 ab
                        simpa [towerPoly, baseOrig, buildBases, hum, hpm_eq, powTri_succ, hm_sub] using hr
                      · have hr := (haddZ w sp m _ _ (hm_sub ▸ hb1.1) hb1.2.1 hb1.2.2 (8 - m + 1) 0 _ (fun i hi => hl0 1 hb i (by omega)) (by omega) j (by omega)).2 ab
                        simpa [towerPoly, baseOrig, buildBases, hum, hpe_eq, evalSplit] using hr
                      · have hr := (haddZ w sp m _ _ (hm_sub ▸ hb2.1) hb2.2.1 hb2.2.2 (8 - m + 1) 0 _ (fun i hi => hl0 2 hb i (by omega)) (by omega) j (by omega)).2 ab
                        simpa [towerPoly, baseOrig, buildBases, hum, hpe_eq, evalSplit] using hr
                      · have hr := (haddZ w sp m _ _ (hm_sub ▸ hb3.1) hb3.2.1 hb3.2.2 (8 - m + 1) 0 _ (fun i hi => hl0 3 hb i (by omega)) (by omega) j (by omega)).2 ab
                        simpa [towerPoly, baseOrig, buildBases, hum, hpe_eq, evalSplit] using hr
                      · have hr := (haddZ w sp m _ _ (hm_sub ▸ hb4.1) hb4.2.1 hb4.2.2 (8 - m + 1) 0 _ (fun i hi => hl0 4 hb i (by omega)) (by omega) j (by omega)).2 ab
                        simpa [towerPoly, baseOrig, buildBases, hum, hpe_eq, evalSplit] using hr
                -- Apply `hstep1` to `m ∈ {1, 2, 3, 4}` and combine with `ihg`
                have hfold_lin : ∀ (ls : List (Int × SplitPolys)) (f : SplitPolys → Int) (a : Int),
                    ls.foldl (fun s p => s + p.1 * f p.2) a = a + ls.foldl (fun s p => s + p.1 * f p.2) 0 := by
                  intro ls f; induction ls with
                  | nil => intro a; simp
                  | cons x xs ihx => intro a; simp only [List.foldl_cons, zero_add]; rw [ihx (a + x.1 * f x.2), ihx (x.1 * f x.2)]; ring
                have h1 : (∀ b < nb, ∀ j, j ≤ 8 - m → BoundedDegZ 8 (((([stepLocM sh w sp 1 _ _ (loc0.getD 0 []),
                    stepLocM sh w sp 2 _ _ (loc0.getD 1 []), stepLocM sh w sp 3 _ _ (loc0.getD 2 []),
                    stepLocM sh w sp 4 _ _ (loc0.getD 3 [])]).getD (m - 1) []).getD b []).getD j [])) ∧
                  ∀ b < nb, ∀ j, j ≤ 8 - m → ∀ ab,
                    evalTriZ (((([stepLocM sh w sp 1 _ _ (loc0.getD 0 []),
                    stepLocM sh w sp 2 _ _ (loc0.getD 1 []), stepLocM sh w sp 3 _ _ (loc0.getD 2 []),
                    stepLocM sh w sp 4 _ _ (loc0.getD 3 [])]).getD (m - 1) []).getD b []).getD j []) (ab / 16) (ab % 16) =
                      evalTriZ (((loc0.getD (m - 1) []).getD b []).getD j []) (ab / 16) (ab % 16) +
                      if j = 0 then 0 else w * polyCoeff (towerPoly sp b j) ab := by
                  interval_cases m
                  · exact hstep1 _ _ _ _ he1.1 he1.2.1 he1.2.2 rfl he0_bd he0_snz he0_ev rfl
                  · exact hstep1 _ _ _ _ he2.1 he2.2.1 he2.2.2 rfl he1.1 he1.2.1 he1.2.2 rfl
                  · exact hstep1 _ _ _ _ he3.1 he3.2.1 he3.2.2 rfl he2.1 he2.2.1 he2.2.2 rfl
                  · exact hstep1 _ _ _ _ he4.1 he4.2.1 he4.2.2 rfl he3.1 he3.2.1 he3.2.2 rfl
                obtain ⟨h2_bd, h2_ev⟩ := ihg _ h1.1
                refine ⟨h2_bd, fun b hb j hj ab => ?_⟩
                simp only [List.foldl_cons, zero_add]
                rw [h2_ev b hb j hj ab, h1.2 b hb j hj ab]
                split_ifs with hj0
                · ring
                · rw [hfold_lin gs' (fun q => polyCoeff (towerPoly q b j) ab) (w * polyCoeff (towerPoly sp b j) ab)]; ring
            -- Now conclude for `bIdx ≥ nb` vs `bIdx < nb`
            by_cases hb_lt : bIdx < nb
            · -- `convolveTower` specification
              have hconv_tw : ∀ (k0 : Nat) (accB : List TriBins) (locZ : List TriPolyZ),
                  (∀ j, k0 + j ≤ 8 - m → BoundedBinsDeg 8 (accB.getD j []) ∧ BoundedDegZ 8 (locZ.getD j [])) →
                  ∀ j, k0 + j ≤ 8 - m →
                    BoundedBinsDeg 8 ((convolveTower m pt.cf12 k0 accB locZ).getD j []) ∧
                    ∀ a b, evalBins (triBinsGet ((convolveTower m pt.cf12 k0 accB locZ).getD j []) a b) =
                      evalBins (triBinsGet (accB.getD j []) a b) +
                      (if k0 + j = 0 then 0
                       else if a + b < k0 + j + m then evalTriZ (locZ.getD j []) a b * evalCf pt.cf12 else 0) := by
                intro k0 accB locZ; induction locZ generalizing k0 accB with
                | nil =>
                  intro hinvZ j hj
                  refine ⟨(hinvZ j hj).1, fun a b => ?_⟩
                  simp only [convolveTower, List.getD_nil, evalTriZ, evalTriZGo, zero_mul, ite_self, add_zero]
                | cons l ls ihl =>
                  intro hinvZ j hj
                  cases k0 with
                  | zero =>
                    cases j with
                    | zero =>
                      cases accB with
                      | nil =>
                        simp only [convolveTower, List.getD_cons_zero, List.getD_nil, Nat.add_zero, if_true, add_zero]
                        exact ⟨⟨by simp, by simp⟩, fun _ _ => rfl⟩
                      | cons a0 as =>
                        simp only [convolveTower, List.getD_cons_zero, Nat.add_zero, if_true, add_zero]
                        exact ⟨(hinvZ 0 hj).1, fun _ _ => rfl⟩
                    | succ j' =>
                      have hrec := ihl 1 accB.tail
                        (fun i hi => by have := hinvZ (i + 1) (by omega); cases accB <;> simpa using this) j' (by omega)
                      cases accB <;> simpa [convolveTower, show 0 + (j' + 1) = 1 + j' by omega] using hrec
                  | succ k0' =>
                    cases j with
                    | zero =>
                      cases accB with
                      | nil =>
                        obtain ⟨hcb, hce⟩ := convolveTriZ_spec (k0' + 1 + m) pt.cf12 ⟨by simp, by simp⟩ (hinvZ 0 hj).2
                        refine ⟨hcb, fun a b => ?_⟩
                        simpa [convolveTower, show k0' + 1 ≠ 0 by omega] using hce a b
                      | cons a0 as =>
                        obtain ⟨hcb, hce⟩ := convolveTriZ_spec (k0' + 1 + m) pt.cf12 (hinvZ 0 hj).1 (hinvZ 0 hj).2
                        refine ⟨hcb, fun a b => ?_⟩
                        simpa [convolveTower, show k0' + 1 ≠ 0 by omega] using hce a b
                    | succ j' =>
                      have hrec := ihl (k0' + 2) accB.tail
                        (fun i hi => by have := hinvZ (i + 1) (by omega); cases accB <;> simpa using this) j' (by omega)
                      cases accB <;> simpa [convolveTower, show k0' + 1 + (j' + 1) = k0' + 2 + j' by omega] using hrec
              -- Evaluate `accumStep` at `(bIdx, k)`
              have hptMasks_spec : ∀ (ms : List Nat) (initM : List (List PolyAB)),
                  initM.length = nb → (∀ b < nb, SortedNZ (getBasisPoly initM b k)) →
                  let mEnd := ms.foldl (fun mAcc mask =>
                    let sgn := maskSign mask
                    let (cU, fU, slU) := slotPolysCorner (shapeRadix sh) (shapeStart sh) (cornerToOrig pt) mask uBase
                    let bsU := buildBases useMarked m fU slU
                    let twU := bsU.map fun p0 => buildShfMaskKTower cU sgn m 0 (8 - m) 0 p0
                    addBasisTowers mAcc twU) initM
                  mEnd.length = nb ∧ SortedNZ (getBasisPoly mEnd bIdx k) ∧
                  ∀ ab, polyCoeff (getBasisPoly mEnd bIdx k) ab =
                    polyCoeff (getBasisPoly initM bIdx k) ab +
                    if k = 0 then 0
                    else if ab / 16 + ab % 16 < k + m then
                      ms.foldl (fun s mask => s + maskSign mask * polyCoeff (towerPoly (slotPolysSplit (shapeRadix sh) (shapeStart sh) pt mask true) bIdx k) ab) 0
                    else 0 := by
                intro ms; induction ms with
                | nil => intro initM hl hs; exact ⟨hl, hs bIdx hb_lt, fun _ => by simp⟩
                | cons mask ms' ihm =>
                  intro initM hl hs
                  have hsp_m := slotPolysSplit_true (shapeRadix sh) (shapeStart sh) pt mask
                  set spm := slotPolysSplit (shapeRadix sh) (shapeStart sh) pt mask true
                  have hsgn_ne : maskSign mask ≠ 0 := by unfold maskSign; split <;> decide
                  have htw_len : ∀ (q : PolyAB), (buildShfMaskKTower spm.c (maskSign mask) m 0 (8 - m) 0 q).length = 8 - m + 1 := by
                    have : ∀ (rem k0 : Nat) (q : PolyAB), (buildShfMaskKTower spm.c (maskSign mask) m 0 rem k0 q).length = rem + 1 := by
                      intro rem; induction rem with | zero => intros; simp [buildShfMaskKTower] | succ rem ih => intros; simp [buildShfMaskKTower, ih]
                    intro q; exact this (8 - m) 0 q
                  have hstep_len : (addBasisTowers initM ((baseOrig spm).map fun p0 => buildShfMaskKTower spm.c (maskSign mask) m 0 (8 - m) 0 p0)).length = nb := by
                    rw [addBasisTowers, addList_length, hl, List.length_map, hlen_bb]; exact Nat.max_self nb
                  have hstep_gb : ∀ b < nb,
                      let next := addBasisTowers initM ((baseOrig spm).map fun p0 => buildShfMaskKTower spm.c (maskSign mask) m 0 (8 - m) 0 p0)
                      SortedNZ (getBasisPoly next b k) ∧
                      ∀ ab, polyCoeff (getBasisPoly next b k) ab =
                        polyCoeff (getBasisPoly initM b k) ab +
                        if k = 0 then 0
                        else if ab / 16 + ab % 16 < k + m then
                          maskSign mask * polyCoeff (towerPoly spm b k) ab
                        else 0 := by
                    intro b hb
                    have htw_b := hshf_tw spm.c (maskSign mask) hsgn_ne (8 - m + 1) 0 ((baseOrig spm).getD b []) (hbase_snz spm b) k (by omega)
                    have hbb_lt : b < (baseOrig spm).length := by rw [hlen_bb]; exact hb
                    have hgb_b : getBasisPoly (addBasisTowers initM ((baseOrig spm).map fun p0 => buildShfMaskKTower spm.c (maskSign mask) m 0 (8 - m) 0 p0)) b k =
                        mergeAddPoly (getBasisPoly initM b k) ((buildShfMaskKTower spm.c (maskSign mask) m 0 (8 - m) 0 ((baseOrig spm).getD b [])).getD k []) := by
                      unfold getBasisPoly addBasisTowers addTower
                      rw [addList_getD, if_pos (by omega), if_pos (by rw [List.length_map]; exact hbb_lt)]
                      have hget_map : (((baseOrig spm).map fun p0 => buildShfMaskKTower spm.c (maskSign mask) m 0 (8 - m) 0 p0).getD b []) =
                          buildShfMaskKTower spm.c (maskSign mask) m 0 (8 - m) 0 ((baseOrig spm).getD b []) := by
                        simp [List.getD_eq_getElem?_getD, hbb_lt]
                      rw [hget_map, addList_getD]
                      have hktw : k < (buildShfMaskKTower spm.c (maskSign mask) m 0 (8 - m) 0 ((baseOrig spm).getD b [])).length := by
                        rw [htw_len]; omega
                      by_cases hki : k < (initM.getD b []).length
                      · rw [if_pos hki, if_pos hktw]
                      · rw [if_neg hki]
                        have hnil_i : (initM.getD b []).getD k [] = [] := by
                          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
                        simp [hnil_i, mergeAddPoly, mergeAddFuel]
                    have hm_s := mergeAddPoly_spec (hs b hb) htw_b.1
                    rw [hgb_b]
                    refine ⟨hm_s.1, fun ab => ?_⟩
                    rw [hm_s.2 ab, htw_b.2 ab]; simp [towerPoly]
                  have hfold_lin : ∀ (ls : List Nat) (f : Nat → Int) (a : Int),
                      ls.foldl (fun s x => s + f x) a = a + ls.foldl (fun s x => s + f x) 0 := by
                    intro ls f; induction ls with
                    | nil => intro a; simp
                    | cons x xs ihx => intro a; simp only [List.foldl_cons, zero_add]; rw [ihx (a + f x), ihx (f x)]; ring
                  simp only [List.foldl_cons, hsp_m]
                  obtain ⟨hl', hs', hev'⟩ := ihm _ hstep_len (fun b hb => (hstep_gb b hb).1)
                  refine ⟨hl', hs', fun ab => ?_⟩
                  rw [hev' ab, (hstep_gb bIdx hb_lt).2 ab]
                  split_ifs with hk0 hact
                  · ring
                  · simp only [List.foldl_cons, zero_add]
                    rw [hfold_lin ms' (fun mask => maskSign mask * polyCoeff (towerPoly (slotPolysSplit (shapeRadix sh) (shapeStart sh) pt mask true) bIdx k) ab)]
                    ring
                  · ring
              -- Assemble `accumCornerFast` vs `accumStep` for `1 ≤ m ≤ 4` and `bIdx < nb`
              have horig_snz : SortedNZ (getBasisPoly aOrig.2 bIdx k) := by
                rw [← hsEq]; exact (triBinsToPolyAB_spec _ (fun a ha => by have := hsBd.2 a ha; omega)).1
              have hinit_m : ∀ b < nb, SortedNZ (getBasisPoly (List.replicate nb (List.replicate (8 - m + 1 - 0) ([] : PolyAB))) b k) := by
                intro b _; unfold getBasisPoly
                have : ((List.replicate nb (List.replicate (8 - m + 1 - 0) ([] : PolyAB))).getD b []).getD k [] = [] := by
                  simp [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split_ifs <;> simp
                rw [this]; exact ⟨List.Pairwise.nil, by simp⟩
              obtain ⟨hpm_len, hpm_snz, hpm_ev⟩ := hptMasks_spec [0, 2, 4, 6, 8, 10, 12, 14] _ (by simp) hinit_m
              have hinit_zero : ∀ ab, polyCoeff (getBasisPoly (List.replicate nb (List.replicate (8 - m + 1 - 0) ([] : PolyAB))) bIdx k) ab = 0 := by
                intro ab; unfold getBasisPoly
                have : ((List.replicate nb (List.replicate (8 - m + 1 - 0) ([] : PolyAB))).getD bIdx []).getD k [] = [] := by
                  simp [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split_ifs <;> simp
                rw [this]; rfl
              have hsum_eq : ∀ ab,
                  ([0, 2, 4, 6, 8, 10, 12, 14] : List Nat).foldl
                    (fun s mask => s + maskSign mask * polyCoeff (towerPoly (slotPolysSplit (shapeRadix sh) (shapeStart sh) pt mask true) bIdx k) ab) 0 =
                  (groupMasks (shapeRadix sh) (shapeStart sh) pt).foldl
                    (fun s p => s + p.1 * polyCoeff (towerPoly p.2 bIdx k) ab) 0 :=
                fun ab => (groupMasks_sum (shapeRadix sh) (shapeStart sh) pt (fun sp => polyCoeff (towerPoly sp bIdx k) ab)).symm
              -- Express `accumStep.2` at `(bIdx, k)`
              have hstep_orig_spec :
                  SortedNZ (getBasisPoly (accumStep sh m 0 (8 - m) aOrig (cornerToOrig pt)).2 bIdx k) ∧
                  ∀ ab, polyCoeff (getBasisPoly (accumStep sh m 0 (8 - m) aOrig (cornerToOrig pt)).2 bIdx k) ab =
                    polyCoeff (getBasisPoly aOrig.2 bIdx k) ab +
                    if k = 0 then 0
                    else if ab / 16 + ab % 16 < k + m then
                      (groupMasks (shapeRadix sh) (shapeStart sh) pt).foldl
                        (fun s p => s + p.1 * polyCoeff (towerPoly p.2 bIdx k) ab) 0 * evalCf pt.cf12
                    else 0 := by
                unfold accumStep; dsimp only
                simp only [cornerToOrig, hkHi_ne, Bool.or_false]
                by_cases hcf0 : evalCf pt.cf12 = 0
                · simp only [hcf0, beq_self_eq_true, if_true]
                  exact ⟨horig_snz, fun ab => by simp [hcf0]⟩
                · have hcf_ne' : (evalCf pt.cf12 == 0) = false := beq_false_of_ne hcf0
                  simp only [hcf_ne', Bool.false_eq_true, if_false, hsh_ne, hm_ne, Bool.or_self]
                  set ptMasks := ([0, 2, 4, 6, 8, 10, 12, 14] : List Nat).foldl (fun mAcc mask =>
                    let sgn := maskSign mask
                    let (cU, fU, slU) := slotPolysCorner (shapeRadix sh) (shapeStart sh) (cornerToOrig pt) mask uBase
                    let bsU := buildBases useMarked m fU slU
                    let twU := bsU.map fun p0 => buildShfMaskKTower cU sgn m 0 (8 - m) 0 p0
                    addBasisTowers mAcc twU) (List.replicate nb (List.replicate (8 - m + 1 - 0) []))
                  have hsc_s := scalePoly_spec (evalCf pt.cf12) hpm_snz
                  have hm_s := mergeAddPoly_spec horig_snz hsc_s.1
                  have hgb_eq : getBasisPoly (addBasisTowers aOrig.2 (ptMasks.map fun tw => tw.map (RankCert.scalePoly (evalCf pt.cf12)))) bIdx k =
                      mergeAddPoly (getBasisPoly aOrig.2 bIdx k) (RankCert.scalePoly (evalCf pt.cf12) (getBasisPoly ptMasks bIdx k)) := by
                    unfold getBasisPoly addBasisTowers addTower
                    rw [addList_getD, if_pos (by omega), if_pos (by rw [List.length_map, hpm_len]; exact hb_lt)]
                    have hgm : (ptMasks.map fun tw => tw.map (RankCert.scalePoly (evalCf pt.cf12))).getD bIdx [] =
                        (ptMasks.getD bIdx []).map (RankCert.scalePoly (evalCf pt.cf12)) := by
                      simp [List.getD_eq_getElem?_getD, hpm_len, hb_lt]
                    rw [hgm, addList_getD]
                    by_cases h1 : k < (aOrig.2.getD bIdx []).length
                    · by_cases h2 : k < (ptMasks.getD bIdx []).length
                      · rw [if_pos h1, if_pos (by simp [h2])]; simp [List.getD_eq_getElem?_getD, h2]
                      · rw [if_pos h1, if_neg (by simp [h2])]
                        have hnil_p : (ptMasks.getD bIdx []).getD k [] = [] := by
                          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
                        simp [hnil_p, RankCert.scalePoly, mergeAddPoly, mergeAddFuel]
                        cases (aOrig.2.getD bIdx []).getD k [] <;> rfl
                    · rw [if_neg h1]
                      have hnil_o : (aOrig.2.getD bIdx []).getD k [] = [] := by
                        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
                      rw [hnil_o]; simp [mergeAddPoly, mergeAddFuel]
                      by_cases h2 : k < (ptMasks.getD bIdx []).length
                      · simp [List.getD_eq_getElem?_getD, h2]
                      · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), RankCert.scalePoly]
                  rw [hgb_eq]
                  refine ⟨hm_s.1, fun ab => ?_⟩
                  rw [hm_s.2 ab, hsc_s.2 ab, hpm_ev ab, hinit_zero ab, zero_add, hsum_eq ab]
                  split_ifs <;> ring
              -- Now check `accumCornerFast.shf` for `grps.isEmpty` vs non-empty
              unfold accumCornerFast; dsimp only
              rw [hcf_ne, if_false, hsh_ne, if_false]
              by_cases hge : (groupMasks (shapeRadix sh) (shapeStart sh) pt).isEmpty = true
              · rw [if_pos hge]
                have hgnil : groupMasks (shapeRadix sh) (shapeStart sh) pt = [] := List.isEmpty_iff.mp hge
                have htail : (([addShfTower0 pt.cf12 (slotPolysSplit (shapeRadix sh) (shapeStart sh) pt 0 true).c 9 0 [[1]]
                    ((aFast.shf.getD 0 []).getD 0 [])] :: aFast.shf.tail).getD mIdx []) = aFast.shf.getD mIdx [] := by
                  cases mIdx with | zero => omega | succ m' => cases aFast.shf <;> simp
                rw [htail]
                refine ⟨hsBd, sortedNZ_ext (triBinsToPolyAB_spec _ (fun a ha => by have := hsBd.2 a ha; omega)).1 hstep_orig_spec.1 fun ab => ?_⟩
                rw [hsEq, hstep_orig_spec.2 ab, hgnil]; simp
              · have hge_f : (groupMasks (shapeRadix sh) (shapeStart sh) pt).isEmpty = false := by
                  cases h : (groupMasks (shapeRadix sh) (shapeStart sh) pt).isEmpty <;> simp_all
                rw [if_neg (by simp [hge_f])]
                set initLoc : List (List (List TriPolyZ)) :=
                  [List.replicate (if sh ≥ 4 then 5 else 1) [],
                   List.replicate (if sh ≥ 4 then 5 else 1) [],
                   List.replicate (if sh ≥ 4 then 5 else 1) [],
                   List.replicate (if sh ≥ 4 then 5 else 1) []]
                have hinitLoc_bd : ∀ b < nb, ∀ j, j ≤ 8 - m → BoundedDegZ 8 (((initLoc.getD (m - 1) []).getD b []).getD j []) := by
                  intro b _ j _
                  have : ((initLoc.getD (m - 1) []).getD b []).getD j [] = [] := by
                    interval_cases m <;> simp [initLoc, List.getD_eq_getElem?_getD, List.getElem?_replicate] <;> split_ifs <;> simp
                  rw [this]; intro _ h; cases h
                have hinitLoc_ev : ∀ ab, evalTriZ (((initLoc.getD (m - 1) []).getD bIdx []).getD k []) (ab / 16) (ab % 16) = 0 := by
                  intro ab
                  have : ((initLoc.getD (m - 1) []).getD bIdx []).getD k [] = [] := by
                    interval_cases m <;> simp [initLoc, List.getD_eq_getElem?_getD, List.getElem?_replicate] <;> split_ifs <;> simp
                  rw [this]; rfl
                obtain ⟨hloc_bd, hloc_ev⟩ := hloc_spec (groupMasks (shapeRadix sh) (shapeStart sh) pt) initLoc hinitLoc_bd
                set loc := (groupMasks (shapeRadix sh) (shapeStart sh) pt).foldl (fun l (w, sp) =>
                  let e0 : TriPolyZ := [[[1]]]
                  let e1 := mulTriZ e0 sp.f.1 sp.f.2
                  let e2 := mulTriZ e1 sp.f.1 sp.f.2
                  let e3 := mulTriZ e2 sp.f.1 sp.f.2
                  let e4 := mulTriZ e3 sp.f.1 sp.f.2
                  [stepLocM sh w sp 1 e0 e1 (l.getD 0 []),
                   stepLocM sh w sp 2 e1 e2 (l.getD 1 []),
                   stepLocM sh w sp 3 e2 e3 (l.getD 2 []),
                   stepLocM sh w sp 4 e3 e4 (l.getD 3 [])]) initLoc
                have hloc_m_len : (loc.getD (m - 1) []).length = nb := by
                  have hnb_pos : (if sh ≥ 4 then 5 else 1) = nb := by
                    simp only [nb, useMarked]; by_cases h4 : 4 ≤ sh <;> simp [h4, hm1]
                  have hll : ∀ (gs : List (Int × SplitPolys)) (l : List (List (List TriPolyZ))),
                      (∀ j < 4, (l.getD j []).length = if sh ≥ 4 then 5 else 1) →
                      ∀ j < 4, ((gs.foldl (fun l (w, sp) =>
                        let e0 : TriPolyZ := [[[1]]]
                        let e1 := mulTriZ e0 sp.f.1 sp.f.2
                        let e2 := mulTriZ e1 sp.f.1 sp.f.2
                        let e3 := mulTriZ e2 sp.f.1 sp.f.2
                        let e4 := mulTriZ e3 sp.f.1 sp.f.2
                        [stepLocM sh w sp 1 e0 e1 (l.getD 0 []),
                         stepLocM sh w sp 2 e1 e2 (l.getD 1 []),
                         stepLocM sh w sp 3 e2 e3 (l.getD 2 []),
                         stepLocM sh w sp 4 e3 e4 (l.getD 3 [])]) l).getD j []).length = if sh ≥ 4 then 5 else 1 := by
                    intro gs; induction gs with
                    | nil => intro l hl; exact hl
                    | cons _ _ ihg => intro l hl; refine ihg _ fun j hj => by interval_cases j <;> (unfold stepLocM; split_ifs <;> simp <;> omega)
                  have hi4 : ∀ j < 4, (initLoc.getD j []).length = if sh ≥ 4 then 5 else 1 := by
                    intro j hj; interval_cases j <;> simp [initLoc]
                  rw [← hnb_pos]; exact hll _ initLoc hi4 (m - 1) (by omega)
                have hzip_get : (List.zipWith (convolveTower m pt.cf12 0) (aFast.shf.getD mIdx []) (loc.getD (m - 1) [])).getD bIdx [] =
                    convolveTower m pt.cf12 0 ((aFast.shf.getD mIdx []).getD bIdx []) ((loc.getD (m - 1) []).getD bIdx []) := by
                  simp only [List.getD_eq_getElem?_getD, List.getElem?_zipWith]
                  have h1 : bIdx < (aFast.shf.getD mIdx []).length := by omega
                  have h2 : bIdx < (loc.getD (m - 1) []).length := by omega
                  simp [h1, h2]
                have hget_m : ([ [addShfTower0 pt.cf12 (slotPolysSplit (shapeRadix sh) (shapeStart sh) pt 0 true).c 9 0 [[1]] ((aFast.shf.getD 0 []).getD 0 [])],
                    List.zipWith (convolveTower 1 pt.cf12 0) (aFast.shf.getD 1 []) (loc.getD 0 []),
                    List.zipWith (convolveTower 2 pt.cf12 0) (aFast.shf.getD 2 []) (loc.getD 1 []),
                    List.zipWith (convolveTower 3 pt.cf12 0) (aFast.shf.getD 3 []) (loc.getD 2 []),
                    List.zipWith (convolveTower 4 pt.cf12 0) (aFast.shf.getD 4 []) (loc.getD 3 []) ]).getD mIdx [] =
                    List.zipWith (convolveTower m pt.cf12 0) (aFast.shf.getD mIdx []) (loc.getD (m - 1) []) := by
                  have hmIdx_pos : 1 ≤ mIdx ∧ mIdx ≤ 4 := by omega
                  interval_cases mIdx <;> simp [hm_idx]
                rw [hget_m, hzip_get]
                obtain ⟨hcb, hce⟩ := hconv_tw 0 ((aFast.shf.getD mIdx []).getD bIdx []) ((loc.getD (m - 1) []).getD bIdx [])
                  (fun j hj => ⟨(hinv j (by omega) bIdx).2.1, hloc_bd bIdx hb_lt j (by omega)⟩) k (by omega)
                have h16_c : ∀ a < ((convolveTower m pt.cf12 0 ((aFast.shf.getD mIdx []).getD bIdx []) ((loc.getD (m - 1) []).getD bIdx [])).getD k []).length,
                    (((convolveTower m pt.cf12 0 ((aFast.shf.getD mIdx []).getD bIdx []) ((loc.getD (m - 1) []).getD bIdx [])).getD k []).getD a []).length ≤ 16 :=
                  fun a ha => by have := hcb.2 a ha; omega
                have h16_o : ∀ a < (((aFast.shf.getD mIdx []).getD bIdx []).getD k []).length,
                    ((((aFast.shf.getD mIdx []).getD bIdx []).getD k []).getD a []).length ≤ 16 :=
                  fun a ha => by have := hsBd.2 a ha; omega
                refine ⟨hcb, sortedNZ_ext (triBinsToPolyAB_spec _ h16_c).1 hstep_orig_spec.1 fun ab => ?_⟩
                rw [polyCoeff_triBinsToPolyAB_simple _ h16_c ab, hce (ab / 16) (ab % 16),
                    ← polyCoeff_triBinsToPolyAB_simple _ h16_o ab, hsEq,
                    hstep_orig_spec.2 ab, hloc_ev bIdx hb_lt k hk ab, hinitLoc_ev ab, zero_add]
                simp only [Nat.zero_add]; split_ifs <;> ring
            · -- `bIdx ≥ nb`: both fast and orig are `[]`
              have hnone_f : (((accumCornerFast sh (shapeRadix sh) (shapeStart sh) aFast pt).shf.getD mIdx []).getD bIdx []) = [] := by
                simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : ((accumCornerFast sh (shapeRadix sh) (shapeStart sh) aFast pt).shf.getD mIdx []).length ≤ bIdx)]
              have hnone_o : ((accumStep sh m 0 (8 - m) aOrig (cornerToOrig pt)).2.getD bIdx []) = [] := by
                simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : (accumStep sh m 0 (8 - m) aOrig (cornerToOrig pt)).2.length ≤ bIdx)]
              rw [hnone_f, getBasisPoly, hnone_o]
              exact ⟨⟨by simp, by simp⟩, rfl⟩
      exact ⟨htot_step.1, hshf_step.1, htot_step.2, hshf_step.2⟩
  have hinit_fl : ((initShapeAcc sh).shf.getD mIdx []).length = nb := by
    unfold initShapeAcc; simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hmIdx, Option.map_some, Option.getD_some, List.length_replicate]
    have hme : (mList sh)[mIdx]'hmIdx = m := by simpa [List.getD_eq_getElem?_getD, hmIdx] using rfl
    rw [hme]; exact hnb_eq
  have hinit_o1 : (accumInit sh m 0 (8 - m)).1.length = nb := by simp [accumInit, nb, useMarked]
  have hinit_o2 : (accumInit sh m 0 (8 - m)).2.length = nb := by simp [accumInit, nb, useMarked]
  have hinit : ∀ k ≤ 8 - m, ∀ bIdx,
      BoundedDeg 8 ((((initShapeAcc sh).tot.getD mIdx []).getD bIdx []).getD k []) ∧
      BoundedBinsDeg 8 ((((initShapeAcc sh).shf.getD mIdx []).getD bIdx []).getD k []) ∧
      triToPolyAB ((((initShapeAcc sh).tot.getD mIdx []).getD bIdx []).getD k []) = getBasisPoly (accumInit sh m 0 (8 - m)).1 bIdx k ∧
      triBinsToPolyAB ((((initShapeAcc sh).shf.getD mIdx []).getD bIdx []).getD k []) = getBasisPoly (accumInit sh m 0 (8 - m)).2 bIdx k := by
    intro k hk bIdx
    have hnil1 : (((initShapeAcc sh).tot.getD mIdx []).getD bIdx []).getD k [] = [] := by
      unfold initShapeAcc; simp [List.getD_eq_getElem?_getD]
      split_ifs <;> simp [List.getElem?_replicate] <;> split_ifs <;> simp
    have hnil2 : (((initShapeAcc sh).shf.getD mIdx []).getD bIdx []).getD k [] = [] := by
      unfold initShapeAcc; simp [List.getD_eq_getElem?_getD]
      split_ifs <;> simp [List.getElem?_replicate] <;> split_ifs <;> simp
    have hnil3 : getBasisPoly (accumInit sh m 0 (8 - m)).1 bIdx k = [] := by
      unfold getBasisPoly accumInit; simp [List.getD_eq_getElem?_getD, List.getElem?_replicate]
      split_ifs <;> simp
    have hnil4 : getBasisPoly (accumInit sh m 0 (8 - m)).2 bIdx k = [] := by
      unfold getBasisPoly accumInit; simp [List.getD_eq_getElem?_getD, List.getElem?_replicate]
      split_ifs <;> simp
    rw [hnil1, hnil2, hnil3, hnil4]
    exact ⟨⟨by simp, by simp⟩, ⟨by simp, by simp⟩, rfl, rfl⟩
  have hres := hfold_eq (buildCornersFast sh) (initShapeAcc sh) (accumInit sh m 0 (8 - m)) hinit_fl hinit_o1 hinit_o2 hinit
  have horig_eq : ((buildCornersFast sh).map cornerToOrig).foldl (accumStep sh m 0 (8 - m)) (accumInit sh m 0 (8 - m)) =
      accumCorners sh m 0 (8 - m) := by
    rw [hcorners]; rfl
  simpa [acc, orig, accumShapeFast, horig_eq] using hres

theorem checkShapeAllFast_sound {sh : Nat} (hsh : sh = 0 ∨ sh = 1 ∨ sh = 2 ∨ sh = 4 ∨ sh = 5)
    (hok : checkShapeAllFast sh = true) :
    ∀ m ∈ mList sh, checkShapeSlice sh m 0 (8 - m) = true := by
  intro m hm
  have hmIdx : ∃ mIdx < (mList sh).length, (mList sh).getD mIdx 0 = m := by
    rcases hsh with rfl | rfl | rfl | rfl | rfl
    · simp [mList] at hm; subst hm; exact ⟨0, by decide, rfl⟩
    all_goals
      simp only [mList, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl
      · exact ⟨0, by decide, rfl⟩
      · exact ⟨1, by decide, rfl⟩
      · exact ⟨2, by decide, rfl⟩
      · exact ⟨3, by decide, rfl⟩
      · exact ⟨4, by decide, rfl⟩
  rcases hmIdx with ⟨mIdx, hmLt, hmEq⟩
  unfold checkShapeAllFast at hok
  have hmOk := List.all_eq_true.mp hok mIdx (List.mem_range.mpr hmLt)
  rw [hmEq] at hmOk
  unfold checkShapeSlice
  refine List.all_eq_true.mpr fun k hk => ?_
  have hk' : k < 8 - m + 1 := by simpa using List.mem_range.mp hk
  have hkOk := List.all_eq_true.mp hmOk k (List.mem_range.mpr hk')
  refine List.all_eq_true.mpr fun outR houtR => ?_
  have hgOk := List.all_eq_true.mp hkOk outR houtR
  have hacc := accumShapeFast_eq hsh mIdx hmLt k (by omega)
  simp only [hmEq] at hacc
  simpa using checkOneGroup_of_fast (fun b => (hacc b).1) (fun b => (hacc b).2.1)
    (fun b => (hacc b).2.2.1) (fun b => (hacc b).2.2.2) hgOk

#print axioms checkShapeAllFast_sound

end Uniform2754.ChainDetailed.Product.RankCert.Fast

