import Uniform2752FinalPProductRankBridge1

/-!
Statement and proofs; built by the lead before landing.

Port of part 2 of carbon-a1 `Uniform2752FinalPProductRanksV2` (lines 544-1149):
`NatBank.build_get`, `diff1D`, and `buildCorners` = the 4D box sum (carbon §3). Namespace `Uniform2754.ChainDetailed.Product.RankCert`, on the definitions of
`Uniform2752FinalPProductRankCertDefs`. Zero open inputs.
-/
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 100000

namespace Uniform2754.ChainDetailed.Product.RankCert

open Finset
open Uniform2754.ChainCompact
open Short2755.Primary.RootGame
open Short2755.Primary.RateAudit
open Short2755.Primary.RootGame.Alias29
open Uniform2754.ChainDetailed.Product.CellCommon
open Uniform2754.ChainDetailed.Product.SharedEBank
open scoped Classical BigOperators

/-! ### Section 3: `NatBank.build_get`, `diff1D`, and `buildCorners` = 4D Box Sum -/

theorem natBank_build_get (f : ℕ → ℕ) :
    ∀ (d base stride idx : ℕ), idx < 2 ^ d →
      (NatBank.build f d base stride).get idx = f (base + idx * stride)
  | 0, base, stride, idx, h => by
      have h0 : idx = 0 := by omega
      subst h0
      simp [NatBank.build, NatBank.get]
  | d + 1, base, stride, idx, h => by
      have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
      have hdiv : idx / 2 < 2 ^ d := by omega
      rw [NatBank.build, NatBank.get]
      by_cases he : idx % 2 = 0
      · rw [if_pos he, natBank_build_get f d base (2 * stride) (idx / 2) hdiv]
        have hid : 2 * (idx / 2) = idx := by omega
        have harg : base + (idx / 2) * (2 * stride) = base + idx * stride := by
          calc base + (idx / 2) * (2 * stride)
              = base + (2 * (idx / 2)) * stride := by ring
            _ = base + idx * stride := by rw [hid]
        rw [harg]
      · rw [if_neg he, natBank_build_get f d (base + stride) (2 * stride) (idx / 2) hdiv]
        have hid : 2 * (idx / 2) + 1 = idx := by omega
        have harg : (base + stride) + (idx / 2) * (2 * stride) = base + idx * stride := by
          calc (base + stride) + (idx / 2) * (2 * stride)
              = base + (2 * (idx / 2) + 1) * stride := by ring
            _ = base + idx * stride := by rw [hid]
        rw [harg]

theorem foldl_range_add (g : ℕ → ℕ) :
    ∀ (n init : ℕ),
      (List.range n).foldl (fun acc b => acc + g b) init = init + ∑ b ∈ Finset.range n, g b
  | 0, init => by simp
  | n + 1, init => by
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        foldl_range_add g n init, Finset.sum_range_succ, Nat.add_assoc]

theorem hatPackedNat_eq_sum (N f : ℕ) :
    hatPackedNat N f =
      ∑ jb ∈ Finset.range 12,
        Short2755.Primary.RootGame.Alias29.bin N f jb * uBaseNat ^ jb := by
  unfold hatPackedNat
  rw [foldl_range_add, Nat.zero_add]

theorem bin_sum_eq_2048_mul {N f : ℕ} (hN : 0 < N) (hcap : N ≤ 2048) (hf : f ≤ N) :
    ∑ jb ∈ Finset.range 12, Short2755.Primary.RootGame.Alias29.bin N f jb = 2048 * f := by
  have hrat := binSum_eq hN hcap hf
  have hN_ne : (N : ℚ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  have hden_ne : (N : ℚ) * 2048 ≠ 0 := mul_ne_zero hN_ne (by norm_num)
  rw [← Finset.sum_div] at hrat
  have hmul : (∑ jb ∈ Finset.range 12,
      (Short2755.Primary.RootGame.Alias29.bin N f jb : ℚ)) = (2048 * f : ℚ) := by
    have h1 := congrArg (· * ((N : ℚ) * 2048)) hrat
    change ((∑ jb ∈ Finset.range 12,
        (Short2755.Primary.RootGame.Alias29.bin N f jb : ℚ)) / ((N : ℚ) * 2048)) *
        ((N : ℚ) * 2048) =
      ((f : ℚ) / (N : ℚ)) * ((N : ℚ) * 2048) at h1
    rw [div_mul_cancel₀ _ hden_ne] at h1
    rw [h1]
    field_simp
    try ring
  exact_mod_cast hmul

theorem diff1D_map_aux {α : Type} (sub : α → α → α) (zero : α) (F : ℕ → α) :
    ∀ (n a : ℕ),
      diff1D sub zero ((List.range n).map fun i => F (a + i)) =
        (List.range n).map fun i => sub (F (a + i)) (if i + 1 < n then F (a + i + 1) else zero)
  | 0, _ => rfl
  | 1, a => by simp [diff1D]
  | n + 2, a => by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      have h1 : (List.range (n + 1)).map ((fun i => F (a + i)) ∘ Nat.succ) =
          (List.range (n + 1)).map (fun j => F (a + 1 + j)) :=
        List.map_congr_left fun j _ => congrArg F (by change a + (j + 1) = a + 1 + j; omega)
      rw [h1]
      have h2 : (List.range (n + 1)).map (fun j => F (a + 1 + j)) =
          F (a + 1) :: (List.range n).map (fun k => F (a + 2 + k)) := by
        rw [List.range_succ_eq_map, List.map_cons, List.map_map, Nat.add_zero]
        exact congrArg (F (a + 1) :: ·)
          (List.map_congr_left fun k _ => congrArg F (by change a + 1 + (k + 1) = a + 2 + k; omega))
      have ih := diff1D_map_aux sub zero F (n + 1) (a + 1)
      rw [h2] at ih ⊢
      change sub (F (a + 0)) (F (a + 1)) ::
          diff1D sub zero (F (a + 1) :: (List.range n).map (fun k => F (a + 2 + k))) = _
      rw [ih]
      symm
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      simp only [Nat.zero_add, Nat.lt_add_one_iff]
      refine congrArg (sub (F (a + 0)) (F (a + 1)) :: ·)
        (List.map_congr_left fun j _ => ?_)
      simp only [Function.comp]
      have ha1 : a + (j + 1) = a + 1 + j := by omega
      have ha2 : a + (j + 1) + 1 = a + 1 + j + 1 := by omega
      rw [ha1]
      simp only [Nat.succ_eq_add_one]
      by_cases hlt : j + 1 ≤ n
      · rw [if_pos (by omega : j + 1 + 1 ≤ n + 1), if_pos hlt]
      · rw [if_neg (by omega : ¬ j + 1 + 1 ≤ n + 1), if_neg hlt]

theorem diff1D_map_range {α : Type} (sub : α → α → α) (zero : α)
    (F : ℕ → α) (L : ℕ) :
    diff1D sub zero ((List.range L).map F) =
      (List.range L).map fun i => sub (F i) (if i + 1 < L then F (i + 1) else zero) := by
  have h := diff1D_map_aux sub zero F L 0
  simpa only [Nat.zero_add] using h

theorem addList_map_aux {α : Type} (op : α → α → α) (F G : ℕ → α) :
    ∀ (n a : ℕ),
      addList op ((List.range n).map fun i => F (a + i))
        ((List.range n).map fun i => G (a + i)) =
      (List.range n).map fun i => op (F (a + i)) (G (a + i))
  | 0, _ => rfl
  | n + 1, a => by
      simp only [List.range_succ_eq_map, List.map_cons, List.map_map]
      have hF : (List.range n).map ((fun i => F (a + i)) ∘ Nat.succ) =
          (List.range n).map (fun i => F (a + 1 + i)) :=
        List.map_congr_left fun i _ => congrArg F (by change a + (i + 1) = a + 1 + i; omega)
      have hG : (List.range n).map ((fun i => G (a + i)) ∘ Nat.succ) =
          (List.range n).map (fun i => G (a + 1 + i)) :=
        List.map_congr_left fun i _ => congrArg G (by change a + (i + 1) = a + 1 + i; omega)
      rw [hF, hG, addList, addList_map_aux op F G n (a + 1)]
      exact congrArg (op (F (a + 0)) (G (a + 0)) :: ·)
        (List.map_congr_left fun i _ => by
          change op (F (a + 1 + i)) (G (a + 1 + i)) = op (F (a + (i + 1))) (G (a + (i + 1)))
          rw [show a + 1 + i = a + (i + 1) by omega])

theorem addList_map_range {α : Type} (op : α → α → α) (F G : ℕ → α) (L : ℕ) :
    addList op ((List.range L).map F) ((List.range L).map G) =
      (List.range L).map fun i => op (F i) (G i) := by
  have h := addList_map_aux op F G L 0
  simpa only [Nat.zero_add] using h

theorem replicate_eq_map_range {α : Type} (c : α) (L : ℕ) :
    List.replicate L c = (List.range L).map (fun _ => c) := by
  induction L with
  | zero => rfl
  | succ L ih =>
      rw [List.replicate_succ, List.range_succ_eq_map, List.map_cons, List.map_map, ih]
      try rfl

theorem map_range_getD {α : Type} (F : ℕ → α) (L : ℕ) (dflt : α)
    {i : ℕ} (hi : i < L) :
    ((List.range L).map F).getD i dflt = F i := by
  have hi_len : i < ((List.range L).map F).length := by
    rw [List.length_map, List.length_range]; exact hi
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_len]
  simp

def mkCornerAt (ct : Cum4) (T x0 x1 x2 x3 : ℕ) (pr : ℤ × ℤ) : Corner :=
  { x0 := x0, x1 := x1, x2 := x2, x3 := x3,
    cs := pr.1, cf := pr.2,
    f0 := x0 == T, f1 := x1 == T, f2 := x2 == T, f3 := x3 == T,
    c01 := getCum4 ct x0 T T T,
    c02 := getCum4 ct x0 x1 T T,
    c03 := getCum4 ct x0 x1 x2 T,
    c04 := getCum4 ct x0 x1 x2 x3,
    c12 := getCum4 ct T x1 T T,
    c13 := getCum4 ct T x1 x2 T,
    c14 := getCum4 ct T x1 x2 x3,
    c23 := getCum4 ct T T x2 T,
    c24 := getCum4 ct T T x2 x3,
    c34 := getCum4 ct T T T x3 }

def rawCell (sh x0 x1 x2 x3 : ℕ) : ℤ × ℤ :=
  let N := shapeRadix sh
  let cap := shapeCap sh
  let ct := buildCum4 cap (peelWords (shapeWord sh) N)
  let hBank := buildHatBank N
  if x0 ≤ cap + 1 ∧ x1 ≤ cap + 1 ∧ x2 ≤ cap + 1 ∧ x3 ≤ cap + 1 then
    let f := getCum4 ct x0 x1 x2 x3
    (((2048 * f : ℕ) : ℤ), ((hBank.get f : ℕ) : ℤ))
  else (0, 0)

def d1Cell (sh x0 x1 x2 x3 : ℕ) : ℤ × ℤ :=
  subPair (rawCell sh x0 x1 x2 x3) (rawCell sh x0 x1 x2 (x3 + 1))

def d2Cell (sh x0 x1 x2 x3 : ℕ) : ℤ × ℤ :=
  subPair (d1Cell sh x0 x1 x2 x3) (d1Cell sh x0 x1 (x2 + 1) x3)

def d3Cell (sh x0 x1 x2 x3 : ℕ) : ℤ × ℤ :=
  subPair (d2Cell sh x0 x1 x2 x3) (d2Cell sh x0 (x1 + 1) x2 x3)

def d4Cell (sh x0 x1 x2 x3 : ℕ) : ℤ × ℤ :=
  subPair (d3Cell sh x0 x1 x2 x3) (d3Cell sh (x0 + 1) x1 x2 x3)

theorem d4Cell_eq_sweep (sh x0 x1 x2 x3 : ℕ) :
    (d4Cell sh x0 x1 x2 x3).1 =
      _root_.Alias29.Transform.sweep 4
        (fun s => (rawCell sh (x0 + (s 0).val) (x1 + (s 1).val)
          (x2 + (s 2).val) (x3 + (s 3).val)).1) ∧
    (d4Cell sh x0 x1 x2 x3).2 =
      _root_.Alias29.Transform.sweep 4
        (fun s => (rawCell sh (x0 + (s 0).val) (x1 + (s 1).val)
          (x2 + (s 2).val) (x3 + (s 3).val)).2) := by
  unfold d4Cell d3Cell d2Cell d1Cell subPair _root_.Alias29.Transform.sweep
  simp only [Fin.cons_zero, Fin.cons_one, Fin.cons_succ, Fin.val_zero, Fin.val_one, Nat.add_zero]
  exact ⟨rfl, rfl⟩

theorem d4Cell_eq_weights {u b : ℕ} (hu : u = 16 ∨ u = 32) (hb : b < 11)
    (x0 x1 x2 x3 : ℕ) :
    let sh := shapeOf u b
    let N := Paths.radix b
    let t := Paths.tuple4 x0 x1 x2 x3
    (d4Cell sh x0 x1 x2 x3).1 =
      ∑ jb ∈ Finset.range 12,
        Uniform2754.ChainMask.weight (Paths.cap b) (Paths.vec b)
          (fun f => Short2755.Primary.RootGame.Alias29.bin N f jb) t ∧
    (d4Cell sh x0 x1 x2 x3).2 =
      ∑ jb ∈ Finset.range 12,
        Uniform2754.ChainMask.weight (Paths.cap b) (Paths.vec b)
          (fun f => Short2755.Primary.RootGame.Alias29.bin N f jb) t * (uBase ^ jb) := by
  obtain ⟨_, _, hN, hcap, hword, _⟩ := shapeOf_cases hu hb
  obtain ⟨hsw1, hsw2⟩ := d4Cell_eq_sweep (shapeOf u b) x0 x1 x2 x3
  have hraw : ∀ s : Fin 4 → Fin 2,
      rawCell (shapeOf u b) (x0 + (s 0).val) (x1 + (s 1).val)
        (x2 + (s 2).val) (x3 + (s 3).val) =
      if ∀ i : Fin 4, Paths.tuple4 x0 x1 x2 x3 i + (s i).val ≤ Paths.cap b + 1 then
        let f := Uniform2754.ChainMask.lookup (Paths.cap b) (Paths.vec b) Finset.univ
          (fun i => Paths.tuple4 x0 x1 x2 x3 i + (s i).val)
        (∑ jb ∈ Finset.range 12,
          (Short2755.Primary.RootGame.Alias29.bin (Paths.radix b) f jb : ℤ),
         ∑ jb ∈ Finset.range 12,
          (Short2755.Primary.RootGame.Alias29.bin (Paths.radix b) f jb : ℤ) * (uBase ^ jb))
      else (0, 0) := by
    intro s
    unfold rawCell
    rw [hN, hcap, hword]
    have hcond : (x0 + (s 0).val ≤ Paths.cap b + 1 ∧ x1 + (s 1).val ≤ Paths.cap b + 1 ∧
        x2 + (s 2).val ≤ Paths.cap b + 1 ∧ x3 + (s 3).val ≤ Paths.cap b + 1) ↔
        (∀ i : Fin 4, Paths.tuple4 x0 x1 x2 x3 i + (s i).val ≤ Paths.cap b + 1) := by
      simp only [forall_fin_four, Paths.tuple4]
      tauto
    by_cases hc : ∀ i : Fin 4, Paths.tuple4 x0 x1 x2 x3 i + (s i).val ≤ Paths.cap b + 1
    · rw [if_pos (hcond.mpr hc), if_pos hc]
      obtain ⟨c0, c1, c2, c3⟩ := hcond.mpr hc
      have hcum := getCum4_eq_lookup b c0 c1 c2 c3
      have htup : Paths.tuple4 (x0 + (s 0).val) (x1 + (s 1).val)
          (x2 + (s 2).val) (x3 + (s 3).val) =
          (fun i : Fin 4 => Paths.tuple4 x0 x1 x2 x3 i + (s i).val) := by
        funext i; fin_cases i <;> rfl
      rw [htup] at hcum
      let f := Uniform2754.ChainMask.lookup (Paths.cap b) (Paths.vec b) Finset.univ
        (fun i => Paths.tuple4 x0 x1 x2 x3 i + (s i).val)
      have hf_le : f ≤ Paths.radix b := by
        change Uniform2754.ChainMask.lookup _ _ _ _ ≤ _
        rw [Uniform2754.ChainMask.lookup_eq (Paths.cap b) (Paths.vec b)
          (fun z i => Paths.bounded b z _)]
        unfold Uniform2754.ChainMask.count
        exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
      have hf_lt : f < 2 ^ 11 :=
        lt_of_le_of_lt (hf_le.trans (show Paths.radix b ≤ 2025 by
          unfold Paths.radix; split_ifs <;> norm_num)) (by norm_num)
      have hh : (buildHatBank (Paths.radix b)).get f = hatPackedNat (Paths.radix b) f := by
        unfold buildHatBank
        rw [natBank_build_get _ 11 0 1 f hf_lt, Nat.zero_add, Nat.mul_one, if_pos hf_le]
      rw [hcum]
      change (((2048 * f : ℕ) : ℤ), (((buildHatBank (Paths.radix b)).get f : ℕ) : ℤ)) = _
      rw [hh, ← bin_sum_eq_2048_mul (Paths.limits b).1 (Paths.limits b).2 hf_le,
        hatPackedNat_eq_sum]
      unfold uBase
      push_cast
      try rfl
    · rw [if_neg (mt hcond.mp hc), if_neg hc]
  constructor
  · rw [hsw1]
    have h1 : (fun s : Fin 4 → Fin 2 =>
        (rawCell (shapeOf u b) (x0 + (s 0).val) (x1 + (s 1).val)
          (x2 + (s 2).val) (x3 + (s 3).val)).1) =
        (fun s : Fin 4 → Fin 2 =>
          ∑ jb ∈ Finset.range 12,
            (if ∀ i : Fin 4, Paths.tuple4 x0 x1 x2 x3 i + (s i).val ≤ Paths.cap b + 1 then
              (Short2755.Primary.RootGame.Alias29.bin (Paths.radix b)
                (Uniform2754.ChainMask.lookup (Paths.cap b) (Paths.vec b) Finset.univ
                  (fun i => Paths.tuple4 x0 x1 x2 x3 i + (s i).val)) jb : ℤ)
            else 0) * 1) := by
      funext s
      rw [hraw s]
      by_cases hc : ∀ i : Fin 4, Paths.tuple4 x0 x1 x2 x3 i + (s i).val ≤ Paths.cap b + 1
      · simp [hc]
      · simp [hc]
    rw [h1, Reentry.ChainBins.Spill.sweepLin]
    refine Finset.sum_congr rfl fun jb _ => ?_
    rw [mul_one]
    try rfl
  · rw [hsw2]
    have h2 : (fun s : Fin 4 → Fin 2 =>
        (rawCell (shapeOf u b) (x0 + (s 0).val) (x1 + (s 1).val)
          (x2 + (s 2).val) (x3 + (s 3).val)).2) =
        (fun s : Fin 4 → Fin 2 =>
          ∑ jb ∈ Finset.range 12,
            (if ∀ i : Fin 4, Paths.tuple4 x0 x1 x2 x3 i + (s i).val ≤ Paths.cap b + 1 then
              (Short2755.Primary.RootGame.Alias29.bin (Paths.radix b)
                (Uniform2754.ChainMask.lookup (Paths.cap b) (Paths.vec b) Finset.univ
                  (fun i => Paths.tuple4 x0 x1 x2 x3 i + (s i).val)) jb : ℤ)
            else 0) * (uBase ^ jb)) := by
      funext s
      rw [hraw s]
      by_cases hc : ∀ i : Fin 4, Paths.tuple4 x0 x1 x2 x3 i + (s i).val ≤ Paths.cap b + 1
      · simp [hc]
      · simp [hc]
    rw [h2, Reentry.ChainBins.Spill.sweepLin]
    try rfl

theorem buildCorners_g4_eq (sh : ℕ) :
    let N := shapeRadix sh
    let cap := shapeCap sh
    let L := cap + 2
    let ct := buildCum4 cap (peelWords (shapeWord sh) N)
    let hBank := buildHatBank N
    let g0 : List (List (List (List (ℤ × ℤ)))) :=
      (List.range L).map fun x0 =>
        (List.range L).map fun x1 =>
          (List.range L).map fun x2 =>
            (List.range L).map fun x3 =>
              let f := getCum4 ct x0 x1 x2 x3
              (((2048 * f : ℕ) : ℤ), ((hBank.get f : ℕ) : ℤ))
    let z1 : List (ℤ × ℤ) := List.replicate L (0, 0)
    let z2 : List (List (ℤ × ℤ)) := List.replicate L z1
    let z3 : List (List (List (ℤ × ℤ))) := List.replicate L z2
    let g1 := g0.map fun p3 => p3.map fun p2 => p2.map fun p1 => diff1D subPair (0, 0) p1
    let g2 := g1.map fun p3 => p3.map fun p2 => diff1D subList1 z1 p2
    let g3 := g2.map fun p3 => diff1D subList2 z2 p3
    diff1D subList3 z3 g3 =
      (List.range L).map fun x0 =>
        (List.range L).map fun x1 =>
          (List.range L).map fun x2 =>
            (List.range L).map fun x3 => d4Cell sh x0 x1 x2 x3 := by
  let N := shapeRadix sh
  let cap := shapeCap sh
  let L := cap + 2
  let ct := buildCum4 cap (peelWords (shapeWord sh) N)
  let hBank := buildHatBank N
  have hg0 :
      ((List.range L).map fun x0 =>
        (List.range L).map fun x1 =>
          (List.range L).map fun x2 =>
            (List.range L).map fun x3 =>
              let f := getCum4 ct x0 x1 x2 x3
              (((2048 * f : ℕ) : ℤ), ((hBank.get f : ℕ) : ℤ))) =
      ((List.range L).map fun x0 =>
        (List.range L).map fun x1 =>
          (List.range L).map fun x2 =>
            (List.range L).map fun x3 => rawCell sh x0 x1 x2 x3) := by
    refine List.map_congr_left fun x0 hx0 => List.map_congr_left fun x1 hx1 =>
      List.map_congr_left fun x2 hx2 => List.map_congr_left fun x3 hx3 => ?_
    have h0 : x0 ≤ cap + 1 := Nat.le_of_lt_succ (List.mem_range.mp hx0)
    have h1 : x1 ≤ cap + 1 := Nat.le_of_lt_succ (List.mem_range.mp hx1)
    have h2 : x2 ≤ cap + 1 := Nat.le_of_lt_succ (List.mem_range.mp hx2)
    have h3 : x3 ≤ cap + 1 := Nat.le_of_lt_succ (List.mem_range.mp hx3)
    unfold rawCell
    rw [if_pos ⟨h0, h1, h2, h3⟩]
  have hg1 : ∀ x0 x1 x2,
      diff1D subPair (0, 0) ((List.range L).map fun x3 => rawCell sh x0 x1 x2 x3) =
        (List.range L).map fun x3 => d1Cell sh x0 x1 x2 x3 := by
    intro x0 x1 x2
    rw [diff1D_map_range]
    refine List.map_congr_left fun x3 _ => ?_
    unfold d1Cell
    by_cases hlt : x3 + 1 < L
    · rw [if_pos hlt]
    · rw [if_neg hlt]
      have hout : ¬ (x3 + 1 ≤ cap + 1) := by dsimp only [L] at hlt; omega
      have hz : rawCell sh x0 x1 x2 (x3 + 1) = (0, 0) := by
        unfold rawCell; exact if_neg (by tauto)
      rw [hz]
  have hg2 : ∀ x0 x1,
      diff1D subList1 (List.replicate L (0, 0))
        ((List.range L).map fun x2 => (List.range L).map fun x3 => d1Cell sh x0 x1 x2 x3) =
      (List.range L).map fun x2 => (List.range L).map fun x3 => d2Cell sh x0 x1 x2 x3 := by
    intro x0 x1
    rw [diff1D_map_range]
    refine List.map_congr_left fun x2 _ => ?_
    by_cases hlt : x2 + 1 < L
    · rw [if_pos hlt]; exact addList_map_range subPair _ _ L
    · rw [if_neg hlt, replicate_eq_map_range (0, 0) L]
      have h0 := addList_map_range subPair (fun x3 => d1Cell sh x0 x1 x2 x3) (fun _ => (0, 0)) L
      refine h0.trans (List.map_congr_left fun x3 _ => ?_)
      have hout : ¬ (x2 + 1 ≤ cap + 1) := by dsimp only [L] at hlt; omega
      have hz : d1Cell sh x0 x1 (x2 + 1) x3 = (0, 0) := by
        unfold d1Cell rawCell subPair
        rw [if_neg (by tauto), if_neg (by tauto)]
        simp
      unfold d2Cell; rw [hz]
  have hg3 : ∀ x0,
      diff1D subList2 (List.replicate L (List.replicate L (0, 0)))
        ((List.range L).map fun x1 =>
          (List.range L).map fun x2 => (List.range L).map fun x3 => d2Cell sh x0 x1 x2 x3) =
      (List.range L).map fun x1 =>
        (List.range L).map fun x2 => (List.range L).map fun x3 => d3Cell sh x0 x1 x2 x3 := by
    intro x0
    rw [diff1D_map_range]
    refine List.map_congr_left fun x1 _ => ?_
    by_cases hlt : x1 + 1 < L
    · rw [if_pos hlt]
      refine (addList_map_range subList1 _ _ L).trans (List.map_congr_left fun x2 _ => ?_)
      exact addList_map_range subPair _ _ L
    · rw [if_neg hlt, replicate_eq_map_range (List.replicate L (0, 0)) L]
      refine (addList_map_range subList1 _ _ L).trans (List.map_congr_left fun x2 _ => ?_)
      rw [replicate_eq_map_range (0, 0) L]
      refine (addList_map_range subPair _ _ L).trans (List.map_congr_left fun x3 _ => ?_)
      have hout : ¬ (x1 + 1 ≤ cap + 1) := by dsimp only [L] at hlt; omega
      have hz : d2Cell sh x0 (x1 + 1) x2 x3 = (0, 0) := by
        unfold d2Cell d1Cell rawCell subPair
        rw [if_neg (by tauto), if_neg (by tauto), if_neg (by tauto), if_neg (by tauto)]
        simp
      unfold d3Cell; rw [hz]
  have hg4 :
      diff1D subList3 (List.replicate L (List.replicate L (List.replicate L (0, 0))))
        ((List.range L).map fun x0 =>
          (List.range L).map fun x1 =>
            (List.range L).map fun x2 => (List.range L).map fun x3 => d3Cell sh x0 x1 x2 x3) =
      (List.range L).map fun x0 =>
        (List.range L).map fun x1 =>
          (List.range L).map fun x2 => (List.range L).map fun x3 => d4Cell sh x0 x1 x2 x3 := by
    rw [diff1D_map_range]
    refine List.map_congr_left fun x0 _ => ?_
    by_cases hlt : x0 + 1 < L
    · rw [if_pos hlt]
      refine (addList_map_range subList2 _ _ L).trans (List.map_congr_left fun x1 _ => ?_)
      refine (addList_map_range subList1 _ _ L).trans (List.map_congr_left fun x2 _ => ?_)
      exact addList_map_range subPair _ _ L
    · rw [if_neg hlt, replicate_eq_map_range _ L]
      refine (addList_map_range subList2 _ _ L).trans (List.map_congr_left fun x1 _ => ?_)
      rw [replicate_eq_map_range _ L]
      refine (addList_map_range subList1 _ _ L).trans (List.map_congr_left fun x2 _ => ?_)
      rw [replicate_eq_map_range (0, 0) L]
      refine (addList_map_range subPair _ _ L).trans (List.map_congr_left fun x3 _ => ?_)
      have hout : ¬ (x0 + 1 ≤ cap + 1) := by dsimp only [L] at hlt; omega
      have hz : d3Cell sh (x0 + 1) x1 x2 x3 = (0, 0) := by
        unfold d3Cell d2Cell d1Cell rawCell subPair
        repeat rw [if_neg (by tauto)]
        simp
      unfold d4Cell; rw [hz]
  have hm1 :
      (((List.range L).map fun x0 =>
        (List.range L).map fun x1 =>
          (List.range L).map fun x2 =>
            (List.range L).map fun x3 => rawCell sh x0 x1 x2 x3).map fun p3 =>
              p3.map fun p2 => p2.map fun p1 => diff1D subPair (0, 0) p1) =
      ((List.range L).map fun x0 =>
        (List.range L).map fun x1 =>
          (List.range L).map fun x2 =>
            (List.range L).map fun x3 => d1Cell sh x0 x1 x2 x3) := by
    rw [List.map_map]
    refine List.map_congr_left fun x0 _ => ?_
    dsimp only [Function.comp_apply]
    rw [List.map_map]
    refine List.map_congr_left fun x1 _ => ?_
    dsimp only [Function.comp_apply]
    rw [List.map_map]
    refine List.map_congr_left fun x2 _ => ?_
    dsimp only [Function.comp_apply]
    exact hg1 x0 x1 x2
  have hm2 :
      (((List.range L).map fun x0 =>
        (List.range L).map fun x1 =>
          (List.range L).map fun x2 =>
            (List.range L).map fun x3 => d1Cell sh x0 x1 x2 x3).map fun p3 =>
              p3.map fun p2 => diff1D subList1 (List.replicate L (0, 0)) p2) =
      ((List.range L).map fun x0 =>
        (List.range L).map fun x1 =>
          (List.range L).map fun x2 =>
            (List.range L).map fun x3 => d2Cell sh x0 x1 x2 x3) := by
    rw [List.map_map]
    refine List.map_congr_left fun x0 _ => ?_
    dsimp only [Function.comp_apply]
    rw [List.map_map]
    refine List.map_congr_left fun x1 _ => ?_
    dsimp only [Function.comp_apply]
    exact hg2 x0 x1
  have hm3 :
      (((List.range L).map fun x0 =>
        (List.range L).map fun x1 =>
          (List.range L).map fun x2 =>
            (List.range L).map fun x3 => d2Cell sh x0 x1 x2 x3).map fun p3 =>
              diff1D subList2 (List.replicate L (List.replicate L (0, 0))) p3) =
      ((List.range L).map fun x0 =>
        (List.range L).map fun x1 =>
          (List.range L).map fun x2 =>
            (List.range L).map fun x3 => d3Cell sh x0 x1 x2 x3) := by
    rw [List.map_map]
    refine List.map_congr_left fun x0 _ => ?_
    dsimp only [Function.comp_apply]
    exact hg3 x0
  try dsimp only
  rw [hg0, hm1, hm2, hm3, hg4]

theorem foldl_flatMap {α β γ : Type} (f : β → γ → β) (xs : List α)
    (g : α → List γ) (init : β) :
    (xs.flatMap g).foldl f init = xs.foldl (fun acc a => (g a).foldl f acc) init := by
  induction xs generalizing init with
  | nil => rfl
  | cons x xs ih => rw [List.flatMap_cons, List.foldl_append, ih]; rfl

theorem foldl_list_hom {α β : Type} (h : β → ℤ) (xs : List α) (L : ℕ)
    (stepIdx : β → α → β) (val : α → ℤ)
    (hxs : ∀ x ∈ xs, ∃ n < L, True)
    (hstep : ∀ acc x, x ∈ xs → h (stepIdx acc x) = h acc + val x)
    (init : β) :
    h (xs.foldl stepIdx init) = h init + (xs.map val).sum := by
  let _ := hxs
  induction xs generalizing init with
  | nil => simp
  | cons x rest ih =>
      rw [List.foldl_cons,
        ih (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
           (fun acc y hy => hstep acc y (List.mem_cons_of_mem _ hy))
           (stepIdx init x),
        hstep init x (List.mem_cons_self ..),
        List.map_cons, List.sum_cons]
      ring

theorem buildCorners_foldl_eq {β : Type} (sh : ℕ)
    (h : β → ℤ) (step : β → Corner → β) (Φ : Corner → ℤ)
    (hstep : ∀ acc pt, h (step acc pt) = h acc + Φ pt)
    (hzero : ∀ pt : Corner, pt.cs = 0 → pt.cf = 0 → Φ pt = 0)
    (init : β) :
    let cap := shapeCap sh
    let T := cap + 1
    let L := cap + 2
    let ct := buildCum4 cap (peelWords (shapeWord sh) (shapeRadix sh))
    h ((buildCorners sh).foldl step init) =
      h init +
        ∑ x0 ∈ Finset.range L, ∑ x1 ∈ Finset.range L,
          ∑ x2 ∈ Finset.range L, ∑ x3 ∈ Finset.range L,
            Φ (mkCornerAt ct T x0 x1 x2 x3 (d4Cell sh x0 x1 x2 x3)) := by
  let N := shapeRadix sh
  let cap := shapeCap sh
  let T := cap + 1
  let L := cap + 2
  let ct := buildCum4 cap (peelWords (shapeWord sh) N)
  have hg := buildCorners_g4_eq sh
  dsimp only at hg
  unfold buildCorners
  dsimp only
  rw [hg]
  try dsimp only [N, cap, T, L, ct]
  have hinner : ∀ {x0 x1 x2 : ℕ} (_ : x0 < L) (_ : x1 < L) (_ : x2 < L) (acc0 : β),
      h (((List.range L).foldr (fun x3 acc =>
        let pr := (((((List.range L).map fun x0' =>
          (List.range L).map fun x1' =>
            (List.range L).map fun x2' =>
              (List.range L).map fun x3' => d4Cell sh x0' x1' x2' x3').getD x0 []).getD x1 []).getD x2 []).getD x3 (0, 0)
        if pr.1 == 0 && pr.2 == 0 then acc
        else mkCornerAt ct T x0 x1 x2 x3 pr :: acc) []).foldl step acc0) =
      h acc0 + ∑ x3 ∈ Finset.range L,
        Φ (mkCornerAt ct T x0 x1 x2 x3 (d4Cell sh x0 x1 x2 x3)) := by
    intro x0 x1 x2 hx0 hx1 hx2 acc0
    rw [map_range_getD _ L [] hx0, map_range_getD _ L [] hx1, map_range_getD _ L [] hx2]
    have haux : ∀ (xs : List ℕ) (_ : ∀ x3 ∈ xs, x3 < L) (a0 : β),
        h ((xs.foldr (fun x3 acc =>
          let pr := ((List.range L).map fun x3' => d4Cell sh x0 x1 x2 x3').getD x3 (0, 0)
          if pr.1 == 0 && pr.2 == 0 then acc
          else mkCornerAt ct T x0 x1 x2 x3 pr :: acc) []).foldl step a0) =
        h a0 + (xs.map fun x3 => Φ (mkCornerAt ct T x0 x1 x2 x3 (d4Cell sh x0 x1 x2 x3))).sum := by
      intro xs
      induction xs with
      | nil => intro _ a0; simp
      | cons x3 rest ih =>
          intro hxs a0
          have hx3 : x3 < L := hxs x3 (List.mem_cons_self ..)
          have hrest : ∀ y ∈ rest, y < L := fun y hy => hxs y (List.mem_cons_of_mem _ hy)
          have hg3 : ((List.range L).map fun x3' => d4Cell sh x0 x1 x2 x3').getD x3 (0, 0) =
              d4Cell sh x0 x1 x2 x3 := map_range_getD _ L (0, 0) hx3
          simp only [List.foldr_cons, hg3, List.map_cons, List.sum_cons]
          by_cases hz : ((d4Cell sh x0 x1 x2 x3).1 == 0 && (d4Cell sh x0 x1 x2 x3).2 == 0) = true
          · rw [if_pos hz, ih hrest a0]
            obtain ⟨hz1, hz2⟩ := Bool.and_eq_true_iff.mp hz
            rw [hzero _ (beq_iff_eq.mp hz1) (beq_iff_eq.mp hz2)]
            try ring
          · rw [if_neg hz, List.foldl_cons, ih hrest (step a0 _), hstep]
            try ring
    rw [haux (List.range L) (fun _ hm => List.mem_range.mp hm) acc0,
      ← List.toFinset_range, List.sum_toFinset _ List.nodup_range]
  have hsumL : ∀ (f : ℕ → ℤ), ((List.range L).map f).sum = ∑ x ∈ Finset.range L, f x := by
    intro f
    rw [← List.toFinset_range, List.sum_toFinset _ List.nodup_range]
  have hfm : ∀ {γ : Type} (xs : List γ) (g : γ → List Corner) (S : γ → ℤ),
      (∀ x ∈ xs, ∀ acc, h ((g x).foldl step acc) = h acc + S x) →
      ∀ acc, h ((xs.flatMap g).foldl step acc) = h acc + (xs.map S).sum := by
    intro γ xs g S hg
    induction xs with
    | nil => intro acc; simp
    | cons x rest ih =>
        intro acc
        rw [List.flatMap_cons, List.foldl_append,
          ih (fun y hy => hg y (List.mem_cons_of_mem _ hy)), hg x (List.mem_cons_self ..),
          List.map_cons, List.sum_cons]
        ring
  rw [hfm (List.range L) _ (fun x0 => ∑ x1 ∈ Finset.range L, ∑ x2 ∈ Finset.range L,
      ∑ x3 ∈ Finset.range L, Φ (mkCornerAt ct T x0 x1 x2 x3 (d4Cell sh x0 x1 x2 x3))) ?_ init,
    hsumL]
  intro x0 hx0 acc
  rw [hfm (List.range L) _ (fun x1 => ∑ x2 ∈ Finset.range L,
      ∑ x3 ∈ Finset.range L, Φ (mkCornerAt ct T x0 x1 x2 x3 (d4Cell sh x0 x1 x2 x3))) ?_ acc,
    hsumL]
  intro x1 hx1 acc1
  rw [hfm (List.range L) _ (fun x2 =>
      ∑ x3 ∈ Finset.range L, Φ (mkCornerAt ct T x0 x1 x2 x3 (d4Cell sh x0 x1 x2 x3))) ?_ acc1,
    hsumL]
  intro x2 hx2 acc2
  exact hinner (List.mem_range.mp hx0) (List.mem_range.mp hx1) (List.mem_range.mp hx2) acc2

end Uniform2754.ChainDetailed.Product.RankCert
