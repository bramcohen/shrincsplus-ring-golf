import Uniform2752FinalPProductRankBridge3

/-!
Statement and proofs; built by the lead before landing.

Port of part 4 of carbon-a1 `Uniform2752FinalPProductRanksV2` (lines 1977-2378):
one-helper `Options u b c` trinomials matching `slotPolysCorner` (carbon §4c). Namespace `Uniform2754.ChainDetailed.Product.RankCert`, on the definitions of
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

private local instance kindFiniteV2 : Fintype Reentry.Paired.ChainHistory.Kind :=
  ⟨{.center, .one, .two, .fresh, .older, .free}, fun c => by cases c <;> simp⟩

/-! #### 1-Helper `Options u b c` Trinomial Matching `slotPolysCorner` -/

def maskSet (mask : ℕ) : Finset ℕ :=
  (Finset.Icc 1 3).filter fun e => ((mask >>> e) &&& 1) = 1

def entryChargeZ (S : Finset ℕ) (zVal : ℤ)
    (c : Reentry.Paired.ChainHistory.Kind) (prof : ℕ → ℕ)
    (y : Reentry.Paired.ChainHistory.Kind) (r : Reentry.Paired.Choice) : ℤ :=
  if Reentry.Paired.ChainHistory.output r = y then
    (((∏ e ∈ S, if (r.run.atSlot e).central then (0 : ℕ) else 1) : ℕ) : ℤ) *
      (if c = .center then ((r.shape.atom 1).copies : ℤ)
       else (((r.shape.atom 1).copies / 2 : ℕ) : ℤ) * (prof r.shape.first : ℤ)) *
      (if r.run.wide then zVal else 1)
  else 0

theorem plain_run (r : Reentry.Run) : (Reentry.Paired.Choice.plain r).run = r := rfl

theorem plain_shape (r : Reentry.Run) : (Reentry.Paired.Choice.plain r).shape = r := rfl

theorem sum_options_eq_list (u b : ℕ) (c : Reentry.Paired.ChainHistory.Kind)
    (g : Reentry.Paired.Choice → ℤ) :
    (∑ opt : Uniform2754.ChainActive.Options u b c, g (Uniform2754.ChainActive.move opt)) =
      ((Reentry.ChainBins.choices u b c).map
        (fun r => if r.shape = .dark then 0 else g r)).sum := by
  let L := Reentry.ChainBins.choices u b c
  let f (r : Reentry.Paired.Choice) : ℤ := if r.shape = .dark then 0 else g r
  have hlist : (∑ j : Fin L.length, f (L.get j)) = (L.map f).sum := by
    rw [← List.toFinset_finRange, List.sum_toFinset _ (List.nodup_finRange _)]
    change ((List.finRange L.length).map (f ∘ L.get)).sum = _
    rw [← List.map_map, List.map_get_finRange]
  have hoff : (∑ j : {j : Fin L.length // ¬ (L.get j).shape ≠ .dark}, f (L.get j.val)) = 0 :=
    Finset.sum_eq_zero fun j _ => if_pos (Classical.not_not.mp j.property)
  rw [← hlist, ← Fintype.sum_subtype_add_sum_subtype (fun j : Fin L.length => (L.get j).shape ≠ .dark),
    hoff, add_zero]
  exact Finset.sum_congr rfl fun j _ => (if_neg j.property).symm

theorem column_plain_eq (b : ℕ) (rn : Reentry.Run)
    {x0 x1 x2 x3 : ℕ} (h0 : x0 ≤ Paths.cap b + 1) (h1 : x1 ≤ Paths.cap b + 1)
    (h2 : x2 ≤ Paths.cap b + 1) (h3 : x3 ≤ Paths.cap b + 1) :
    let T := Paths.cap b + 1
    let ct := buildCum4 (Paths.cap b) (peelWords (Paths.lookup b) (Paths.radix b))
    let a2 := rn.atom 2
    Uniform2754.ChainMask.column (Paths.cap b) (Paths.vec b)
        (Uniform2754.ChainActive.channel rn) (Paths.tuple4 x0 x1 x2 x3) =
      if (if a2.visit = 0 then x0 == T else if a2.visit = 1 then x1 == T
          else if a2.visit = 2 then x2 == T else if a2.visit = 3 then x3 == T else true) = true
      then
        getCum4 ct
          (if a2.lo ≤ 0 ∧ 0 < a2.hi then x0 else T)
          (if a2.lo ≤ 1 ∧ 1 < a2.hi then x1 else T)
          (if a2.lo ≤ 2 ∧ 2 < a2.hi then x2 else T)
          (if a2.lo ≤ 3 ∧ 3 < a2.hi then x3 else T)
      else 0 := by
  intro T ct a2
  unfold Uniform2754.ChainMask.column Uniform2754.ChainActive.channel Paths.select
  dsimp only
  have t0 : Paths.tuple4 x0 x1 x2 x3 0 = x0 := rfl
  have t1 : Paths.tuple4 x0 x1 x2 x3 1 = x1 := rfl
  have t2 : Paths.tuple4 x0 x1 x2 x3 2 = x2 := rfl
  have t3 : Paths.tuple4 x0 x1 x2 x3 3 = x3 := rfl
  have hauto :
      (∀ i ∈ (Finset.univ.filter fun i : Fin 4 => a2.visit = i.val),
        Paths.tuple4 x0 x1 x2 x3 i = T) ↔
      ((if a2.visit = 0 then x0 == T else if a2.visit = 1 then x1 == T
        else if a2.visit = 2 then x2 == T else if a2.visit = 3 then x3 == T else true) = true) := by
    simp only [mem_filter_iff, Finset.mem_univ, true_and, forall_fin_four,
      Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 by rfl, t0, t1, t2, t3]
    by_cases hv0 : a2.visit = 0
    · simp [hv0]
    · by_cases hv1 : a2.visit = 1
      · simp [hv0, hv1]
      · by_cases hv2 : a2.visit = 2
        · simp [hv0, hv1, hv2]
        · by_cases hv3 : a2.visit = 3
          · simp [hv0, hv1, hv2, hv3]
          · simp [hv0, hv1, hv2, hv3]
  rw [if_congr hauto rfl rfl]
  have h := lookup_interval_eq_getCum4 b a2.lo a2.hi h0 h1 h2 h3
  dsimp only at h
  exact if_congr Iff.rfl h rfl

theorem rootRuns_list_eq :
    Reentry.rootRuns =
      [.initial 0, .initial 1, .initial 2, .initial 3, .initial 4] := by decide

theorem inRuns0_eq :
    Reentry.inRuns 0 =
      [.visit 0, .send 0, .joins 0 1, .joins 0 2, .joins 0 3, .joins 0 4] := by decide

theorem inRuns1_eq :
    Reentry.inRuns 1 =
      [.visit 1, .send 1, .joins 1 2, .joins 1 3, .joins 1 4] := by decide

theorem inRuns2_eq :
    Reentry.inRuns 2 = [.visit 2, .send 2, .joins 2 3, .joins 2 4] := by decide

theorem inRuns3_eq :
    Reentry.inRuns 3 = [.visit 3, .send 3, .joins 3 4] := by decide

theorem activeRuns_list_eq {st : ℕ} (hst : st = 0 ∨ st = 2 ∨ st = 3 ∨ st = 4) :
    Reentry.activeRuns st false ++ Reentry.activeRuns st true =
      (if st ≤ 0 then Reentry.inRuns 0 else []) ++
      (if st ≤ 1 then Reentry.inRuns 1 else []) ++
      (if st ≤ 2 then Reentry.inRuns 2 else []) ++
      (if st ≤ 3 then Reentry.inRuns 3 else []) := by
  rcases hst with rfl | rfl | rfl | rfl <;> decide

def maskProdNat (mask : ℕ) (rn : Reentry.Run) : ℕ :=
  ∏ e ∈ maskSet mask, if (rn.atSlot e).central then (0 : ℕ) else 1

theorem maskProd_initial (mask : ℕ)
    (hm : mask = 0 ∨ mask = 2 ∨ mask = 4 ∨ mask = 6 ∨
          mask = 8 ∨ mask = 10 ∨ mask = 12 ∨ mask = 14) :
    maskProdNat mask (.initial 0) = 1 ∧
    maskProdNat mask (.initial 1) = (if (mask &&& 2) == 0 then 1 else 0) ∧
    maskProdNat mask (.initial 2) = (if (mask &&& 6) == 0 then 1 else 0) ∧
    maskProdNat mask (.initial 3) = (if (mask &&& 14) == 0 then 1 else 0) ∧
    maskProdNat mask (.initial 4) = (if (mask &&& 14) == 0 then 1 else 0) := by
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem maskProd_inRuns (mask : ℕ)
    (hm : mask = 0 ∨ mask = 2 ∨ mask = 4 ∨ mask = 6 ∨
          mask = 8 ∨ mask = 10 ∨ mask = 12 ∨ mask = 14) :
    (∀ i < 4, maskProdNat mask (.visit i) = 1 ∧ maskProdNat mask (.send i) = 1) ∧
    maskProdNat mask (.joins 0 1) = (if (mask &&& 2) == 0 then 1 else 0) ∧
    maskProdNat mask (.joins 0 2) = (if (mask &&& 6) == 0 then 1 else 0) ∧
    maskProdNat mask (.joins 0 3) = (if (mask &&& 14) == 0 then 1 else 0) ∧
    maskProdNat mask (.joins 0 4) = (if (mask &&& 14) == 0 then 1 else 0) ∧
    maskProdNat mask (.joins 1 2) = (if (mask &&& 4) == 0 then 1 else 0) ∧
    maskProdNat mask (.joins 1 3) = (if (mask &&& 12) == 0 then 1 else 0) ∧
    maskProdNat mask (.joins 1 4) = (if (mask &&& 12) == 0 then 1 else 0) ∧
    maskProdNat mask (.joins 2 3) = (if (mask &&& 8) == 0 then 1 else 0) ∧
    maskProdNat mask (.joins 2 4) = (if (mask &&& 8) == 0 then 1 else 0) ∧
    maskProdNat mask (.joins 3 4) = 1 := by
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def evalPlainRunList (b : ℕ) (S : Finset ℕ) (zVal : ℤ)
    (c : Reentry.Paired.ChainHistory.Kind) (prof : ℕ → ℕ)
    (y : Reentry.Paired.ChainHistory.Kind) (t : Uniform2754.ChainMask.Quad)
    (rns : List Reentry.Run) : ℤ :=
  ((rns.map Reentry.Paired.Choice.plain).map fun r =>
    if r.shape = .dark then 0
    else
      (Uniform2754.ChainMask.column (Paths.cap b) (Paths.vec b)
        (Uniform2754.ChainActive.channel r.run) t : ℤ) *
        entryChargeZ S zVal c prof y r).sum

theorem slotPolysCorner_center_eq (u b : ℕ)
    {x0 x1 x2 x3 : ℕ} (h0 : x0 ≤ Paths.cap b + 1) (h1 : x1 ≤ Paths.cap b + 1)
    (h2 : x2 ≤ Paths.cap b + 1) (h3 : x3 ≤ Paths.cap b + 1)
    (pr : ℤ × ℤ) {mask : ℕ}
    (hm : mask = 0 ∨ mask = 2 ∨ mask = 4 ∨ mask = 6 ∨
          mask = 8 ∨ mask = 10 ∨ mask = 12 ∨ mask = 14)
    (zVal : ℤ) (y : Reentry.Paired.ChainHistory.Kind) :
    let T := Paths.cap b + 1
    let ct := buildCum4 (Paths.cap b) (peelWords (Paths.lookup b) (Paths.radix b))
    let pt := mkCornerAt ct T x0 x1 x2 x3 pr
    let cTri := (slotPolysCorner (Paths.radix b) (Reentry.starts u b) pt mask zVal).1
    (∑ opt : Uniform2754.ChainActive.Options u b .center,
      (Uniform2754.ChainMask.column (Paths.cap b) (Paths.vec b)
        (Uniform2754.ChainActive.channel (Uniform2754.ChainActive.move opt).run)
        (Paths.tuple4 x0 x1 x2 x3) : ℤ) *
      entryChargeZ (maskSet mask) zVal .center (fun _ => 1) y
        (Uniform2754.ChainActive.move opt)) =
    triAt cTri y := by
  intro T ct pt cTri
  rw [sum_options_eq_list u b .center (fun r =>
    (Uniform2754.ChainMask.column (Paths.cap b) (Paths.vec b)
      (Uniform2754.ChainActive.channel r.run) (Paths.tuple4 x0 x1 x2 x3) : ℤ) *
    entryChargeZ (maskSet mask) zVal .center (fun _ => 1) y r)]
  unfold Reentry.ChainBins.choices
  rw [if_pos rfl]
  change evalPlainRunList b (maskSet mask) zVal .center (fun _ => 1) y
    (Paths.tuple4 x0 x1 x2 x3) Reentry.rootRuns = _
  rw [rootRuns_list_eq]
  obtain ⟨mp0, mp1, mp2, mp3, mp4⟩ := maskProd_initial mask hm
  unfold evalPlainRunList entryChargeZ
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  repeat rw [plain_run]
  repeat rw [plain_shape]
  simp only [reduceCtorEq, ite_false]
  rw [column_plain_eq b (.initial 0) h0 h1 h2 h3,
    column_plain_eq b (.initial 1) h0 h1 h2 h3,
    column_plain_eq b (.initial 2) h0 h1 h2 h3,
    column_plain_eq b (.initial 3) h0 h1 h2 h3,
    column_plain_eq b (.initial 4) h0 h1 h2 h3]
  change _ = triAt (slotPolysCorner (Paths.radix b) (Reentry.starts u b) _ mask zVal).1 y
  simp only [maskProdNat] at mp0 mp1 mp2 mp3 mp4
  simp only [mp0, mp1, mp2, mp3, mp4]
  have htop := getCum4_top_eq_radix b
  try dsimp only [pt, ct, T]
  unfold slotPolysCorner mkCornerAt
  cases y
  all_goals simp (config := {decide := true}) only [Reentry.Run.atom, Reentry.Run.streak,
    Reentry.Run.wide, Reentry.Run.first, triAt, htop, Nat.cast_one, one_mul, mul_one, if_true,
    ite_false, Bool.and_eq_true, zero_mul, mul_zero, add_zero, zero_add]
  all_goals (try split_ifs) <;> simp_all <;> push_cast <;> first | done | ring

theorem evalPlain_inRuns_eq (b : ℕ)
    {x0 x1 x2 x3 : ℕ} (h0 : x0 ≤ Paths.cap b + 1) (h1 : x1 ≤ Paths.cap b + 1)
    (h2 : x2 ≤ Paths.cap b + 1) (h3 : x3 ≤ Paths.cap b + 1)
    (pr : ℤ × ℤ) {mask : ℕ}
    (hm : mask = 0 ∨ mask = 2 ∨ mask = 4 ∨ mask = 6 ∨
          mask = 8 ∨ mask = 10 ∨ mask = 12 ∨ mask = 14)
    (zVal : ℤ) {c : Reentry.Paired.ChainHistory.Kind} (hc : c ≠ .center)
    (prof : ℕ → ℕ) (y : Reentry.Paired.ChainHistory.Kind) :
    let T := Paths.cap b + 1
    let ct := buildCum4 (Paths.cap b) (peelWords (Paths.lookup b) (Paths.radix b))
    let pt := mkCornerAt ct T x0 x1 x2 x3 pr
    let sl := (slotPolysCorner (Paths.radix b) 0 pt mask zVal).2.2
    evalPlainRunList b (maskSet mask) zVal c prof y (Paths.tuple4 x0 x1 x2 x3)
        (Reentry.inRuns 0) = (prof 0 : ℤ) * triAt sl.1 y ∧
    evalPlainRunList b (maskSet mask) zVal c prof y (Paths.tuple4 x0 x1 x2 x3)
        (Reentry.inRuns 1) = (prof 1 : ℤ) * triAt sl.2.1 y ∧
    evalPlainRunList b (maskSet mask) zVal c prof y (Paths.tuple4 x0 x1 x2 x3)
        (Reentry.inRuns 2) = (prof 2 : ℤ) * triAt sl.2.2.1 y ∧
    evalPlainRunList b (maskSet mask) zVal c prof y (Paths.tuple4 x0 x1 x2 x3)
        (Reentry.inRuns 3) = (prof 3 : ℤ) * triAt sl.2.2.2 y := by
  intro T ct pt sl
  obtain ⟨mpvs, mp01, mp02, mp03, mp04, mp12, mp13, mp14, mp23, mp24, mp34⟩ :=
    maskProd_inRuns mask hm
  have htop := getCum4_top_eq_radix b
  have hv0 := (mpvs 0 (by norm_num)).1; have hs0 := (mpvs 0 (by norm_num)).2
  have hv1 := (mpvs 1 (by norm_num)).1; have hs1 := (mpvs 1 (by norm_num)).2
  have hv2 := (mpvs 2 (by norm_num)).1; have hs2 := (mpvs 2 (by norm_num)).2
  have hv3 := (mpvs 3 (by norm_num)).1; have hs3 := (mpvs 3 (by norm_num)).2
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [inRuns0_eq]
    unfold evalPlainRunList entryChargeZ
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    repeat rw [plain_run]
    repeat rw [plain_shape]
    simp only [reduceCtorEq, ite_false, if_neg hc]
    rw [column_plain_eq b (.visit 0) h0 h1 h2 h3,
      column_plain_eq b (.send 0) h0 h1 h2 h3,
      column_plain_eq b (.joins 0 1) h0 h1 h2 h3,
      column_plain_eq b (.joins 0 2) h0 h1 h2 h3,
      column_plain_eq b (.joins 0 3) h0 h1 h2 h3,
      column_plain_eq b (.joins 0 4) h0 h1 h2 h3]
    change _ = (prof 0 : ℤ) * triAt (slotPolysCorner (Paths.radix b) 0 _ mask zVal).2.2.1 y
    simp only [maskProdNat] at hv0 hs0 mp01 mp02 mp03 mp04
    simp only [hv0, hs0, mp01, mp02, mp03, mp04]
    try dsimp only [pt, ct, T]
    unfold slotPolysCorner mkCornerAt
    cases y
    all_goals simp (config := {decide := true}) only [Reentry.Run.atom, Reentry.Run.streak,
      Reentry.Run.wide, Reentry.Run.first, triAt, htop, Nat.cast_one, one_mul, mul_one, if_true,
      ite_false, Bool.and_eq_true, zero_mul, mul_zero, add_zero, zero_add]
    all_goals (try split_ifs) <;> simp_all <;> push_cast <;> first | done | ring
  · rw [inRuns1_eq]
    unfold evalPlainRunList entryChargeZ
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    repeat rw [plain_run]
    repeat rw [plain_shape]
    simp only [reduceCtorEq, ite_false, if_neg hc]
    rw [column_plain_eq b (.visit 1) h0 h1 h2 h3,
      column_plain_eq b (.send 1) h0 h1 h2 h3,
      column_plain_eq b (.joins 1 2) h0 h1 h2 h3,
      column_plain_eq b (.joins 1 3) h0 h1 h2 h3,
      column_plain_eq b (.joins 1 4) h0 h1 h2 h3]
    change _ = (prof 1 : ℤ) * triAt (slotPolysCorner (Paths.radix b) 0 _ mask zVal).2.2.2.1 y
    simp only [maskProdNat] at hv1 hs1 mp12 mp13 mp14
    simp only [hv1, hs1, mp12, mp13, mp14]
    try dsimp only [pt, ct, T]
    unfold slotPolysCorner mkCornerAt
    cases y
    all_goals simp (config := {decide := true}) only [Reentry.Run.atom, Reentry.Run.streak,
      Reentry.Run.wide, Reentry.Run.first, triAt, htop, Nat.cast_one, one_mul, mul_one, if_true,
      ite_false, Bool.and_eq_true, zero_mul, mul_zero, add_zero, zero_add]
    all_goals (try split_ifs) <;> simp_all <;> push_cast <;> first | done | ring
  · rw [inRuns2_eq]
    unfold evalPlainRunList entryChargeZ
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    repeat rw [plain_run]
    repeat rw [plain_shape]
    simp only [reduceCtorEq, ite_false, if_neg hc]
    rw [column_plain_eq b (.visit 2) h0 h1 h2 h3,
      column_plain_eq b (.send 2) h0 h1 h2 h3,
      column_plain_eq b (.joins 2 3) h0 h1 h2 h3,
      column_plain_eq b (.joins 2 4) h0 h1 h2 h3]
    change _ = (prof 2 : ℤ) * triAt (slotPolysCorner (Paths.radix b) 0 _ mask zVal).2.2.2.2.1 y
    simp only [maskProdNat] at hv2 hs2 mp23 mp24
    simp only [hv2, hs2, mp23, mp24]
    try dsimp only [pt, ct, T]
    unfold slotPolysCorner mkCornerAt
    cases y
    all_goals simp (config := {decide := true}) only [Reentry.Run.atom, Reentry.Run.streak,
      Reentry.Run.wide, Reentry.Run.first, triAt, htop, Nat.cast_one, one_mul, mul_one, if_true,
      ite_false, Bool.and_eq_true, zero_mul, mul_zero, add_zero, zero_add]
    all_goals (try split_ifs) <;> simp_all <;> push_cast <;> first | done | ring
  · rw [inRuns3_eq]
    unfold evalPlainRunList entryChargeZ
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    repeat rw [plain_run]
    repeat rw [plain_shape]
    simp only [reduceCtorEq, ite_false, if_neg hc]
    rw [column_plain_eq b (.visit 3) h0 h1 h2 h3,
      column_plain_eq b (.send 3) h0 h1 h2 h3,
      column_plain_eq b (.joins 3 4) h0 h1 h2 h3]
    change _ = (prof 3 : ℤ) * triAt (slotPolysCorner (Paths.radix b) 0 _ mask zVal).2.2.2.2.2 y
    simp only [maskProdNat] at hv3 hs3 mp34
    simp only [hv3, hs3, mp34]
    try dsimp only [pt, ct, T]
    unfold slotPolysCorner mkCornerAt
    cases y
    all_goals simp (config := {decide := true}) only [Reentry.Run.atom, Reentry.Run.streak,
      Reentry.Run.wide, Reentry.Run.first, triAt, htop, Nat.cast_one, one_mul, mul_one, if_true,
      ite_false, Bool.and_eq_true, zero_mul, mul_zero, add_zero, zero_add]
    all_goals (try split_ifs) <;> simp_all <;> push_cast <;> first | done | ring

theorem slotPolysCorner_entrant_eq {u b : ℕ} (hu : u = 16 ∨ u = 32) (hb : b < 11)
    {x0 x1 x2 x3 : ℕ} (h0 : x0 ≤ Paths.cap b + 1) (h1 : x1 ≤ Paths.cap b + 1)
    (h2 : x2 ≤ Paths.cap b + 1) (h3 : x3 ≤ Paths.cap b + 1)
    (pr : ℤ × ℤ) {mask : ℕ}
    (hm : mask = 0 ∨ mask = 2 ∨ mask = 4 ∨ mask = 6 ∨
          mask = 8 ∨ mask = 10 ∨ mask = 12 ∨ mask = 14)
    (zVal : ℤ) {c : Reentry.Paired.ChainHistory.Kind} (hc : c ≠ .center)
    (prof : ℕ → ℕ) (y : Reentry.Paired.ChainHistory.Kind) :
    let T := Paths.cap b + 1
    let ct := buildCum4 (Paths.cap b) (peelWords (Paths.lookup b) (Paths.radix b))
    let pt := mkCornerAt ct T x0 x1 x2 x3 pr
    let sl := (slotPolysCorner (Paths.radix b) (Reentry.starts u b) pt mask zVal).2.2
    let combTri : ℤ × ℤ × ℤ :=
      ((prof 0 : ℤ) * sl.1.1 + (prof 1 : ℤ) * sl.2.1.1 +
        (prof 2 : ℤ) * sl.2.2.1.1 + (prof 3 : ℤ) * sl.2.2.2.1,
       (prof 0 : ℤ) * sl.1.2.1 + (prof 1 : ℤ) * sl.2.1.2.1 +
        (prof 2 : ℤ) * sl.2.2.1.2.1 + (prof 3 : ℤ) * sl.2.2.2.2.1,
       (prof 0 : ℤ) * sl.1.2.2 + (prof 1 : ℤ) * sl.2.1.2.2 +
        (prof 2 : ℤ) * sl.2.2.1.2.2 + (prof 3 : ℤ) * sl.2.2.2.2.2)
    (∑ opt : Uniform2754.ChainActive.Options u b c,
      (Uniform2754.ChainMask.column (Paths.cap b) (Paths.vec b)
        (Uniform2754.ChainActive.channel (Uniform2754.ChainActive.move opt).run)
        (Paths.tuple4 x0 x1 x2 x3) : ℤ) *
      entryChargeZ (maskSet mask) zVal c prof y
        (Uniform2754.ChainActive.move opt)) =
    triAt combTri y := by
  intro T ct pt sl combTri
  dsimp only [combTri, sl, pt, ct, T]
  have hst : Reentry.starts u b = 0 ∨ Reentry.starts u b = 2 ∨
      Reentry.starts u b = 3 ∨ Reentry.starts u b = 4 := by
    rcases hu with rfl | rfl <;> interval_cases b <;> simp [Reentry.starts]
  rw [sum_options_eq_list u b c (fun r =>
    (Uniform2754.ChainMask.column (Paths.cap b) (Paths.vec b)
      (Uniform2754.ChainActive.channel r.run) (Paths.tuple4 x0 x1 x2 x3) : ℤ) *
    entryChargeZ (maskSet mask) zVal c prof y r)]
  unfold Reentry.ChainBins.choices
  rw [if_neg hc, List.map_cons, List.map_cons, if_pos (plain_shape .dark), List.sum_cons, zero_add]
  change evalPlainRunList b (maskSet mask) zVal c prof y (Paths.tuple4 x0 x1 x2 x3)
    (Reentry.activeRuns (Reentry.starts u b) false ++
     Reentry.activeRuns (Reentry.starts u b) true) = _
  rw [activeRuns_list_eq hst]
  have happ : ∀ l1 l2 : List Reentry.Run,
      evalPlainRunList b (maskSet mask) zVal c prof y (Paths.tuple4 x0 x1 x2 x3) (l1 ++ l2) =
        evalPlainRunList b (maskSet mask) zVal c prof y (Paths.tuple4 x0 x1 x2 x3) l1 +
        evalPlainRunList b (maskSet mask) zVal c prof y (Paths.tuple4 x0 x1 x2 x3) l2 := by
    intro l1 l2
    unfold evalPlainRunList
    rw [List.map_append, List.map_append, List.sum_append]
  rw [happ, happ, happ]
  obtain ⟨e0, e1, e2, e3⟩ := evalPlain_inRuns_eq b h0 h1 h2 h3 pr hm zVal hc prof y
  rcases hst with h0s | h2s | h3s | h4s
  · rw [h0s]; simp only [Nat.le_refl, Nat.zero_le, ite_true, e0, e1, e2, e3]
    cases y <;> simp [triAt, slotPolysCorner, mkCornerAt] <;> ring
  · rw [h2s]
    have hnil : evalPlainRunList b (maskSet mask) zVal c prof y (Paths.tuple4 x0 x1 x2 x3) [] = 0 := rfl
    simp only [show ¬ (2 ≤ 0) by omega, show ¬ (2 ≤ 1) by omega, Nat.le_refl,
      show 2 ≤ 3 by omega, ite_false, ite_true, hnil, e2, e3]
    cases y <;> simp [triAt, slotPolysCorner, mkCornerAt] <;> ring
  · rw [h3s]
    have hnil : evalPlainRunList b (maskSet mask) zVal c prof y (Paths.tuple4 x0 x1 x2 x3) [] = 0 := rfl
    simp only [show ¬ (3 ≤ 0) by omega, show ¬ (3 ≤ 1) by omega, show ¬ (3 ≤ 2) by omega,
      Nat.le_refl, ite_false, ite_true, hnil, e3]
    cases y <;> simp [triAt, slotPolysCorner, mkCornerAt] <;> ring
  · rw [h4s]
    have hnil : evalPlainRunList b (maskSet mask) zVal c prof y (Paths.tuple4 x0 x1 x2 x3) [] = 0 := rfl
    simp only [show ¬ (4 ≤ 0) by omega, show ¬ (4 ≤ 1) by omega, show ¬ (4 ≤ 2) by omega,
      show ¬ (4 ≤ 3) by omega, ite_false, hnil]
    cases y <;> simp [triAt, slotPolysCorner, mkCornerAt]

end Uniform2754.ChainDetailed.Product.RankCert
