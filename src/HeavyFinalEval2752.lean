import HeavyStreamFinal2752
import HeavyFortyTable2752

/-!
# Computable cell evaluator for `Heavy.finalDate`

Bridges `HeavyStreamFinal2752` (`ClosePool.Stream.result`, `CensusIndex.index`,
`RouteDigits.shortRate`, `stream_bound`) to a pure `List`-based rational
evaluator (`evalCell`) with no `Classical.choice`, so that each of the 408
`(k, n, j)` cells closes by `decide +kernel`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.LateCount.Full
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical

namespace RouteDigits.Eval
open JointPrice LargePort Packed
open _root_.Uniform2752.Heavy.Final
open _root_.Alias29.FastEnd
open Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
open Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.ClosePool.Stream (result result_eq)

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000

/-- Convert a `Key` directly to its `CensusIndex` lookup item (definitionally `jointKey z` on `Cell n`). -/
def keyItem (z : Key) : _root_.Uniform2752.Heavy.Final.Profile :=
  ⟨z.1, z.2.recent, z.2.high, z.2.mid⟩

/-- Computable enumeration of `cells n` without duplicates. -/
def cellList (n : ℕ) : List Key :=
  (List.range (n + 1)).flatMap fun c =>
    (List.range (n + 1)).flatMap fun a =>
      (List.range 4).flatMap fun h =>
        (List.range 2).filterMap fun m =>
          if c ≤ a ∧ h + m ≤ a then some (c, ⟨a, h, m⟩) else none

theorem mem_cellList (n : ℕ) (z : Key) : z ∈ cellList n ↔ z ∈ cells n := by
  rcases z with ⟨c, ⟨a, h, m⟩⟩
  simp only [cellList, cells, grid, mem_filter, mem_product, mem_range, mem_image,
    List.mem_flatMap, List.mem_filterMap, List.mem_range, Option.ite_none_right_eq_some,
    Option.some.injEq, Prod.mk.injEq, Profile.mk.injEq]
  constructor
  · rintro ⟨c', hc', a', ha', h', hh', m', hm', ⟨hca, hhm⟩, rfl, rfl, rfl, rfl⟩
    exact ⟨⟨hc', ⟨(a, h, m), ⟨ha', hh', hm'⟩, rfl⟩⟩, hca, hhm⟩
  · rintro ⟨⟨hc, ⟨⟨a', h', m'⟩, ⟨ha', hh', hm'⟩, eq⟩⟩, hca, hhm⟩
    injection eq with ea eh em
    subst ea; subst eh; subst em
    exact ⟨c, hc, a, ha', h, hh', m, hm', ⟨hca, hhm⟩, rfl, rfl, rfl, rfl⟩

private theorem nodup_filterMap_of_inj {α β : Type} {f : α → Option β}
    (hinj : ∀ a₁ a₂ b, f a₁ = some b → f a₂ = some b → a₁ = a₂) :
    ∀ {l : List α}, l.Nodup → (l.filterMap f).Nodup
  | [], _ => List.nodup_nil
  | a :: l, h => by
    obtain ⟨ha, hl⟩ := List.nodup_cons.mp h
    rw [List.filterMap_cons]
    cases hf : f a with
    | none => exact nodup_filterMap_of_inj hinj hl
    | some b =>
      refine List.nodup_cons.mpr ⟨?_, nodup_filterMap_of_inj hinj hl⟩
      intro hb
      obtain ⟨a', ha', hf'⟩ := List.mem_filterMap.mp hb
      exact ha (hinj a a' b hf hf' ▸ ha')

theorem nodup_cellList (n : ℕ) : (cellList n).Nodup := by
  unfold cellList
  rw [List.nodup_flatMap]
  refine ⟨fun c _ => ?_, ?_⟩
  · rw [List.nodup_flatMap]
    refine ⟨fun a _ => ?_, ?_⟩
    · rw [List.nodup_flatMap]
      refine ⟨fun h _ => ?_, ?_⟩
      · refine nodup_filterMap_of_inj (fun m₁ m₂ z h₁ h₂ => ?_) List.nodup_range
        simp only [Option.ite_none_right_eq_some, Option.some.injEq] at h₁ h₂
        rcases h₁ with ⟨_, rfl⟩
        rcases h₂ with ⟨_, h₂⟩
        injection h₂ with _ hp
        injection hp with _ _ hm'
        exact hm'.symm
      · refine List.Pairwise.imp (fun {h₁ h₂} hne => ?_) List.nodup_range
        intro z hz₁ hz₂
        simp only [List.mem_filterMap, Option.ite_none_right_eq_some, Option.some.injEq] at hz₁ hz₂
        rcases hz₁ with ⟨_, _, _, rfl⟩
        rcases hz₂ with ⟨_, _, _, eq⟩
        injection eq with _ hp
        injection hp with _ hh _
        exact hne hh.symm
    · refine List.Pairwise.imp (fun {a₁ a₂} hne => ?_) List.nodup_range
      intro z hz₁ hz₂
      simp only [List.mem_flatMap, List.mem_filterMap, Option.ite_none_right_eq_some,
        Option.some.injEq] at hz₁ hz₂
      rcases hz₁ with ⟨_, _, _, _, _, rfl⟩
      rcases hz₂ with ⟨_, _, _, _, _, eq⟩
      injection eq with _ hp
      injection hp with ha _ _
      exact hne ha.symm
  · refine List.Pairwise.imp (fun {c₁ c₂} hne => ?_) List.nodup_range
    intro z hz₁ hz₂
    simp only [List.mem_flatMap, List.mem_filterMap, Option.ite_none_right_eq_some,
      Option.some.injEq] at hz₁ hz₂
    rcases hz₁ with ⟨_, _, _, _, _, _, _, rfl⟩
    rcases hz₂ with ⟨_, _, _, _, _, _, _, eq⟩
    injection eq with hc _
    exact hne hc.symm

/-- Computable enumeration of `degrees p n` without duplicates. -/
def degList (p : Fin 44) (n : ℕ) : List ℕ :=
  if 40 ≤ p.val then (List.range (n + 1 - 3)).map (· + 3)
  else (List.range 9).map (· + 3)

theorem mem_degList (p : Fin 44) (n d : ℕ) : d ∈ degList p n ↔ d ∈ degrees p n := by
  unfold degList degrees
  by_cases h : 40 ≤ p.val
  · simp only [if_pos h, List.mem_map, List.mem_range, mem_Icc]
    constructor
    · rintro ⟨x, hx, rfl⟩; omega
    · intro ⟨hlo, hhi⟩; exact ⟨d - 3, by omega, by omega⟩
  · simp only [if_neg h, List.mem_map, List.mem_range, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩
    · rintro ⟨m, rfl⟩; exact ⟨m.val, m.isLt, rfl⟩

theorem nodup_degList (p : Fin 44) (n : ℕ) : (degList p n).Nodup := by
  unfold degList
  split
  · exact List.Nodup.map (fun _ _ h => Nat.add_right_cancel h) List.nodup_range
  · exact List.Nodup.map (fun _ _ h => Nat.add_right_cancel h) List.nodup_range

/-- Sparse fold over `cellList`: skips cells with `CensusIndex.read census = 0`. -/
def sumActive (census : CensusIndex.Table) (f : Key → ℚ) (xs : List Key) : ℚ :=
  xs.foldl (fun acc z =>
    let y := CensusIndex.read census (keyItem z)
    if y == 0 then acc else acc + (y : ℚ) * f z) 0

private theorem sumActive_aux (census : CensusIndex.Table) (f : Key → ℚ) (xs : List Key) (acc : ℚ) :
    xs.foldl (fun a z =>
      let y := CensusIndex.read census (keyItem z)
      if y == 0 then a else a + (y : ℚ) * f z) acc =
    acc + (xs.map (fun z => (CensusIndex.read census (keyItem z) : ℚ) * f z)).sum := by
  induction xs generalizing acc with
  | nil => simp
  | cons z zs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    by_cases hy : CensusIndex.read census (keyItem z) = 0
    · simp only [hy, beq_self_eq_true, ↓reduceIte, Nat.cast_zero, zero_mul, zero_add]
      exact ih acc
    · have hne : (CensusIndex.read census (keyItem z) == 0) = false := beq_false_of_ne hy
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      rw [ih, add_assoc]

theorem sumActive_eq (census : CensusIndex.Table) (f : Key → ℚ) (xs : List Key) :
    sumActive census f xs =
      (xs.map (fun z => (CensusIndex.read census (keyItem z) : ℚ) * f z)).sum := by
  simpa [sumActive] using sumActive_aux census f xs 0

/-- Computable maximum of a nonnegative rate over a list of keys. -/
def topOfList (f : Key → ℚ) (xs : List Key) : ℚ :=
  xs.foldl (fun acc z => max acc (f z)) 0

private theorem topOfList_ge_acc (f : Key → ℚ) (xs : List Key) (acc : ℚ) :
    acc ≤ xs.foldl (fun a z => max a (f z)) acc := by
  induction xs generalizing acc with
  | nil => exact le_rfl
  | cons z zs ih => exact (le_max_left acc (f z)).trans (ih _)

private theorem topOfList_mem_aux (f : Key → ℚ) (xs : List Key) (acc : ℚ) :
    ∀ z ∈ xs, f z ≤ xs.foldl (fun a w => max a (f w)) acc := by
  induction xs generalizing acc with
  | nil => intro z hz; cases hz
  | cons w ws ih =>
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hmem
    · exact (le_max_right acc (f z)).trans (topOfList_ge_acc f ws _)
    · exact ih (max acc (f w)) z hmem

theorem topOfList_nonneg (f : Key → ℚ) (xs : List Key) : 0 ≤ topOfList f xs :=
  topOfList_ge_acc f xs 0

theorem le_topOfList (f : Key → ℚ) (xs : List Key) {z : Key} (hz : z ∈ xs) :
    f z ≤ topOfList f xs :=
  topOfList_mem_aux f xs 0 z hz

/-- Computable ceiling of a rational number to `ℕ`. -/
def ceilQ (q : ℚ) : ℕ :=
  if q ≤ 0 then 0 else (q.num.toNat + q.den - 1) / q.den

theorem le_ceilQ (q : ℚ) : q ≤ (ceilQ q : ℚ) := by
  unfold ceilQ
  split
  · rename_i hle
    simpa using hle
  · rename_i hgt
    have hpos : 0 < q := lt_of_not_ge hgt
    have hnum_pos : 0 < q.num := Rat.num_pos.mpr hpos
    have hden_pos : 0 < q.den := q.den_pos
    have hnum_eq : (q.num.toNat : ℤ) = q.num := Int.toNat_of_nonneg (le_of_lt hnum_pos)
    have hnat : q.num.toNat ≤ ((q.num.toNat + q.den - 1) / q.den) * q.den := by
      have hdiv := Nat.div_add_mod (q.num.toNat + q.den - 1) q.den
      have hmod := Nat.mod_lt (q.num.toNat + q.den - 1) hden_pos
      omega
    have hrat : (q.num : ℚ) ≤ (((q.num.toNat + q.den - 1) / q.den : ℕ) : ℚ) * (q.den : ℚ) := by
      rw [← hnum_eq]
      exact_mod_cast hnat
    have hden_q : (0 : ℚ) < (q.den : ℚ) := by exact_mod_cast hden_pos
    rw [← Rat.num_div_den q]
    exact (div_le_iff₀ hden_q).mpr hrat

/-- Fast degree-level check: when a degree's path coefficients are both 0,
its entire contribution is 0 without scanning `cellList`. -/
def degZero (p : Fin 44) (d : ℕ) : Bool :=
  if 40 ≤ p.val then
    decide (sizeFactor d * atDegree (span p.val) d (fun _ => 1) = 0) &&
    decide (sizeFactor d * carried p d 44 = 0)
  else if d < 11 then
    decide (offA p d = 0) && decide (carried p d 40 = 0)
  else false

theorem shortRate_eq_zero_of_degZero (L : Book) (p : Fin 44) (n d : ℕ) (z : Key)
    (hz : degZero p d = true) : shortRate L p n d z = 0 := by
  unfold degZero at hz
  unfold shortRate
  by_cases h40 : 40 ≤ p.val
  · simp only [if_pos h40, Bool.and_eq_true, decide_eq_true_eq] at hz ⊢
    rw [hz.1, hz.2]
    ring
  · simp only [if_neg h40] at hz ⊢
    by_cases h11 : d < 11
    · simp only [if_pos h11, Bool.and_eq_true, decide_eq_true_eq] at hz ⊢
      rw [hz.1, hz.2]
      ring
    · simp [if_neg h11] at hz

/-- Computable rational moment for one degree `d`, using `topOfList` as upper bound. -/
def degBillEval (L : Book) (p : Fin 44) (n : ℕ) (wQ : ℚ)
    (census : CensusIndex.Table) (E : ℕ) (d : ℕ) : ℚ :=
  if degZero p d then 0
  else
    let s := sumActive census (shortRate L p n d) (cellList n)
    let tail := if E == 0 then 0 else 2 * (E : ℚ) * topOfList (shortRate L p n d) (cellList n)
    wQ * (s + tail) / 2 ^ 256

/-- Computable sum of `degBillEval` across all degrees in bucket `i : Fin 9`. -/
def groupBillEval (L : Book) (p : Fin 44) (n : ℕ) (wQ : ℚ)
    (census : CensusIndex.Table) (E : ℕ) (i : Fin 9) : ℚ :=
  ((degList p n).filter (fun d => decide (bucket d = i))).foldl
    (fun acc d => acc + degBillEval L p n wQ census E d) 0

/-- Computable total ticks for one `(k, n, p, cut)` cell. -/
def evalCell (L : Book) (k : Fin 3) (n : ℕ) (p : Fin 44) (cut : ℕ) (wQ : ℚ) : ℕ :=
  let a := result k n cut p.val
  let census := CensusIndex.index (rowFor k n p.val) a.1
  (List.finRange 9).foldl
    (fun acc i => acc + ceilQ (groupBillEval L p n wQ census a.2 i)) 0

private theorem foldl_add_eq_sum {α : Type} (f : α → ℚ) (xs : List α) (acc : ℚ) :
    xs.foldl (fun a x => a + f x) acc = acc + (xs.map f).sum := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih => simp [List.foldl_cons, List.map_cons, List.sum_cons, ih, add_assoc]

private theorem foldl_nat_cast_eq {α : Type} (f : α → ℕ) (xs : List α) (acc : ℕ) :
    (xs.foldl (fun a x => a + f x) acc : ℚ) = (acc : ℚ) + (xs.map (fun x => (f x : ℚ))).sum := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih => simp [List.foldl_cons, List.map_cons, List.sum_cons, ih, Nat.cast_add, add_assoc]

private theorem sum_cell_eq (n : ℕ) (f : Key → ℚ) :
    (∑ z : Cell n, f z.val) = ((cellList n).map f).sum := by
  rw [Finset.sum_attach (cells n) f]
  have hto : (cellList n).toFinset = cells n := by
    ext z
    rw [List.mem_toFinset, mem_cellList]
  rw [← hto, List.sum_toFinset f (nodup_cellList n)]

private theorem degBillEval_bound (L : Book) (ok : L.valid) {k : Fin 3} {n : ℕ} {p : Fin 44}
    (hn : 0 < n) (hi : n ≤ 45) (lo : 36 ≤ p.val) (cut d : ℕ) (hd : d ∈ degrees p n) :
    let a := result k n cut p.val
    let census := CensusIndex.index (rowFor k n p.val) a.1
    W k n * (∑ z : Cell n, mass k hn p.isLt z.val * price p n d z.val) ≤
      degBillEval L p n (W k n) census a.2 d := by
  intro a census
  have u (z : Cell n) : price p n d z.val ≤ shortRate L p n d z.val :=
    (rate_le L ok lo hi hd z.property).trans_eq
      ((short_eq L p z.property d).trans (fast_eq L p hi z.property d)).symm
  by_cases hzero : degZero p d = true
  · have hrate0 : ∀ z : Cell n, price p n d z.val = 0 := fun z =>
      le_antisymm ((u z).trans_eq (shortRate_eq_zero_of_degZero L p n d z.val hzero))
        (price_nn p n d z.val)
    simp only [degBillEval, hzero, ↓reduceIte, hrate0, mul_zero, sum_const_zero, le_rfl]
  · have hfalse : degZero p d = false := Bool.eq_false_iff.mpr hzero
    refine le_trans (mul_le_mul_of_nonneg_left (sum_le_sum fun z _ =>
      mul_le_mul_of_nonneg_left (u z) (mass_nn k hn p.isLt z.val)) (W_nonneg k n)) ?_
    let M := fun z : Cell n => mass k hn p.isLt z.val
    let Y := fun z : Cell n => (CensusIndex.read census (jointKey z) : ℚ)
    let N := fun z : Cell n => max (Y z) (2 ^ 256 * M z)
    have hres : a = ClosePool.Stream.run (rowFor k n p.val) cut (p.val + 1) :=
      result_eq k n cut lo p.isLt
    have hYeq : Y = ClosePool.Stream.paid (n := n) (rowFor k n p.val) cut := by
      funext z
      change (CensusIndex.read (CensusIndex.index (rowFor k n p.val) a.1) (jointKey z) : ℚ) = _
      rw [hres]
      rfl
    have hEeq : (a.2 : ℚ) = (ClosePool.Stream.loss (rowFor k n p.val) cut : ℚ) := by
      change (a.2 : ℚ) = ((ClosePool.Stream.run (rowFor k n p.val) cut (p.val + 1)).2 : ℚ)
      rw [hres]
    have hloss : (∑ z : Cell n, (N z - Y z)) ≤ 2 * (a.2 : ℚ) := by
      simp only [N, hYeq, hEeq]
      exact ClosePool.Stream.run_loss k hn p.isLt (by omega) cut
    have hpl := price_loss N Y M (fun z => shortRate L p n d z.val)
      (a.2 : ℚ) (topOfList (shortRate L p n d) (cellList n))
      (fun _ => le_max_right _ _) (fun _ => le_max_left _ _) hloss
      (fun z => (price_nn _ _ _ _).trans (u z))
      (fun z => le_topOfList (shortRate L p n d) (cellList n) ((mem_cellList n z.val).mpr z.property))
      (topOfList_nonneg (shortRate L p n d) (cellList n))
    have hsum : (∑ z : Cell n, Y z * shortRate L p n d z.val) =
        sumActive census (shortRate L p n d) (cellList n) := by
      rw [sumActive_eq, ← sum_cell_eq n (fun z => (CensusIndex.read census (keyItem z) : ℚ) * shortRate L p n d z)]
      rfl
    have htail : 2 * (a.2 : ℚ) * topOfList (shortRate L p n d) (cellList n) =
        (if a.2 == 0 then 0 else 2 * (a.2 : ℚ) * topOfList (shortRate L p n d) (cellList n)) := by
      by_cases hE : a.2 = 0
      · simp [hE]
      · have hne : (a.2 == 0) = false := beq_false_of_ne hE
        simp [hne]
    simp only [degBillEval, hfalse, Bool.false_eq_true, ↓reduceIte]
    rw [← hsum, ← htail]
    apply (le_div_iff₀ (by positivity : (0 : ℚ) < 2 ^ 256)).mpr
    rw [mul_assoc, mul_comm _ ((2 : ℚ) ^ 256)]
    exact mul_le_mul_of_nonneg_left hpl (W_nonneg k n)

private theorem groupBillEval_eq (L : Book) (p : Fin 44) (n : ℕ) (wQ : ℚ)
    (census : CensusIndex.Table) (E : ℕ) (i : Fin 9) :
    groupBillEval L p n wQ census E i =
      groups (degrees p n) (degBillEval L p n wQ census E) i := by
  unfold groupBillEval groups
  rw [foldl_add_eq_sum, zero_add]
  have hnd : ((degList p n).filter (fun d => decide (bucket d = i))).Nodup :=
    (nodup_degList p n).filter _
  have hto : ((degList p n).filter (fun d => decide (bucket d = i))).toFinset =
      (degrees p n).filter (fun d => bucket d = i) := by
    ext d
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, mem_filter, mem_degList]
  rw [← hto, List.sum_toFinset _ hnd]

/-- Single-cell soundness theorem: if `evalCell L k n p cut wQ ≤ dateCap k n p.val`
holds (by `decide +kernel`), then `W k n * prob n (deepAt p.val k n) ≤ dateCap k n p.val`. -/
theorem evalCell_bound (L : Book) (ok : L.valid) {k : Fin 3} {n : ℕ} {p : Fin 44}
    (hn : 0 < n) (hi : n ≤ 45) (lo : 36 ≤ p.val) (cut : ℕ) {wQ : ℚ}
    (hw : W k n = wQ)
    (hcheck : decide (evalCell L k n p cut wQ ≤ dateCap k n p.val) = true) :
    W k n * prob n (deepAt p.val k n) ≤ dateCap k n p.val := by
  have hle : evalCell L k n p cut wQ ≤ dateCap k n p.val := of_decide_eq_true hcheck
  refine (physical_joint k hn lo).trans ?_
  rw [mul_sum]
  let a := result k n cut p.val
  let census := CensusIndex.index (rowFor k n p.val) a.1
  refine (sum_le_sum fun d hd => degBillEval_bound L ok hn hi lo cut d hd).trans ?_
  rw [hw, ← regroup]
  have heval : (evalCell L k n p cut wQ : ℚ) =
      ∑ i : Fin 9, (ceilQ (groupBillEval L p n wQ census a.2 i) : ℚ) := by
    rw [← List.toFinset_finRange, List.sum_toFinset _ (List.nodup_finRange _)]
    unfold evalCell
    rw [foldl_nat_cast_eq, Nat.cast_zero, zero_add]
    rfl
  refine (sum_le_sum fun i _ => ?_).trans (heval ▸ Nat.cast_le.mpr hle)
  rw [← groupBillEval_eq]
  exact le_ceilQ _

/-- Full `Heavy.finalDate` (exact `FinalAssembly2752.lean:46` type) from the
408 computable `evalCell` checks. -/
theorem final_of_eval (L : Book) (ok : L.valid)
    (checks : ∀ k : Fin 3, ∀ u : Fin 17, ∀ t : Fin 8,
      ∃ cut : ℕ, ∃ wQ : ℚ, W k (u.val + 29) = wQ ∧
        decide (evalCell L k (u.val + 29) ⟨t.val + 36, by omega⟩ cut wQ ≤
          dateCap k (u.val + 29) (t.val + 36)) = true) :
    ∀ k i, i ∈ range 98 → live k i → i + 1 < 46 →
      ∀ j ∈ Ico 36 44, W k (i + 1) * prob (i + 1) (deepAt j k (i + 1)) ≤ dateCap k (i + 1) j := by
  apply final_iff.mpr
  intro k u t
  obtain ⟨cut, wQ, hw, hcheck⟩ := checks k u t
  rw [← late_exact _ _ _ (by omega)]
  exact evalCell_bound (p := ⟨t.val + 36, by omega⟩) L ok (by omega) (by omega) (by dsimp; omega)
    cut hw hcheck

/-- `C5+.3` per-load hoisted check for all `3 × 8 = 24` cells at load `n ∈ 29..45`:
evaluating inside one `decide +kernel` call keeps `shortRate` hot in `m_whnf_cache`
across `k : Fin 3` (`3×`) and `ClosePool.Stream.seed`/`layer28`/`sharedPair` hot
across `t : Fin 8` (`2.7×`). -/
def checkLoad (L : Book) (n : ℕ) (cuts : Fin 3 → ℕ) (wQ : Fin 3 → ℚ) : Bool :=
  (List.finRange 8).all fun t =>
    let p : Fin 44 := ⟨t.val + 36, by omega⟩
    (List.finRange 3).all fun k =>
      decide (evalCell L k n p (cuts k) (wQ k) ≤ dateCap k n p.val)

theorem checkLoad_sound (L : Book) (ok : L.valid) {n : ℕ} (hn : 0 < n) (hi : n ≤ 45)
    (cuts : Fin 3 → ℕ) (wQ : Fin 3 → ℚ)
    (hw : ∀ k : Fin 3, W k n = wQ k)
    (hcheck : checkLoad L n cuts wQ = true) :
    ∀ k : Fin 3, ∀ t : Fin 8,
      W k n * prob n (deepAt (t.val + 36) k n) ≤ dateCap k n (t.val + 36) := by
  intro k t
  unfold checkLoad at hcheck
  have ht := List.all_eq_true.mp hcheck t (List.mem_finRange t)
  have hk := List.all_eq_true.mp ht k (List.mem_finRange k)
  exact evalCell_bound (p := ⟨t.val + 36, by omega⟩) L ok hn hi (by dsimp; omega)
    (cuts k) (hw k) hk

/-- Full `Heavy.finalDate` (exact `FinalAssembly2752.lean:46` type) from the
17 per-load `C5+.3` hoisted slab checks (`n = 29..45`). -/
theorem final_of_loads (L : Book) (ok : L.valid)
    (cuts : Fin 17 → Fin 3 → ℕ) (wQ : Fin 17 → Fin 3 → ℚ)
    (hw : ∀ u : Fin 17, ∀ k : Fin 3, W k (u.val + 29) = wQ u k)
    (hload : ∀ u : Fin 17, checkLoad L (u.val + 29) (cuts u) (wQ u) = true) :
    ∀ k i, i ∈ range 98 → live k i → i + 1 < 46 →
      ∀ j ∈ Ico 36 44, W k (i + 1) * prob (i + 1) (deepAt j k (i + 1)) ≤ dateCap k (i + 1) j := by
  apply final_iff.mpr
  intro k u t
  rw [← late_exact _ _ _ (by omega)]
  exact checkLoad_sound L ok (by omega) (by omega) (cuts u) (wQ u) (hw u) (hload u) k t

#print axioms mem_cellList
#print axioms nodup_cellList
#print axioms mem_degList
#print axioms nodup_degList
#print axioms sumActive_eq
#print axioms le_ceilQ
#print axioms evalCell_bound
#print axioms final_of_eval
#print axioms checkLoad_sound
#print axioms final_of_loads
end
end RouteDigits.Eval
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
