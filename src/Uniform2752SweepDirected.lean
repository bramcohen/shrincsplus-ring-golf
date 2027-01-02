import Uniform2752S1bRankPacking
import PriceEightReady2752
import Uniform2752LargeSweepProfileCap
import Uniform2752LargePortTotals
import Uniform2752MarkedSweep
import Amount

/-!
# Directed 8-bracket sweep evaluation via `LawBox` (`3.1.3`)

Connects `SweepMatrix.Schedule` (defined from `FirstCover.Rank.Packed.count` and
`FirstCover.UnionLaw.guardPrice` with 88-bit `rho`) to a pure-`ℕ` backward DP at
grid `2^200` reusing the already-verified `S1b.selectBoxK` (`LawBox`) and
`Packed.terminal` tables.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.SweepDirected
open Finset Contacts Paths Batch MiddleBand SweepMatrix
open FirstCover FirstCover.Rank FirstCover.Rank.Packed FirstCover.Rank.Packed.S1b
open _root_.Short2755.Primary.Grid.Join.CoverageSplit.Rare (fast fastEq)
open _root_.Alias29.Digest (Ticket)
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

/-- Numeric parameters for one `(k, q, e)` sweep bracket:
- `P`: 11 block arrival numerators (each `< 2048`),
- `rho`: 44 direction-miss numerators in units of `2^-88` (each `≤ 2^88`),
- `guard`: terminal guard rate numerator. -/
structure SweepParams where
  P : List ℕ
  rho : List ℕ
  guard : ℕ

def SweepParams.pAt (sp : SweepParams) (b : Fin 11) : ℕ :=
  sp.P.getD b.val 0

def SweepParams.rhoAt (sp : SweepParams) (b : Fin 11) (i : Fin 4) : ℕ :=
  sp.rho.getD (4 * b.val + i.val) 0

/-- Bitwise 4-mask product in units of `2^-352` (`(2^88)^4`). -/
def maskProd88 (rho : Fin 4 → ℕ) (i : ℕ) : ℕ :=
  (if i % 2 = 1 then rho 0 else 2^88) *
  (if i / 2 % 2 = 1 then rho 1 else 2^88) *
  (if i / 4 % 2 = 1 then rho 2 else 2^88) *
  (if i / 8 % 2 = 1 then rho 3 else 2^88)

theorem maskProd88_eq (rho : Fin 4 → ℕ) (i : ℕ) :
    (∏ j : Fin 4, if j ∈ decode i then (rho j : ℚ) / 2^88 else 1) =
      (maskProd88 rho i : ℚ) / (2^352 : ℚ) := by
  have h0 : ((0 : Fin 4) ∈ decode i) ↔ i % 2 = 1 := by simp [decode]
  have h1 : ((1 : Fin 4) ∈ decode i) ↔ i / 2 % 2 = 1 := by simp [decode]
  have h2 : ((2 : Fin 4) ∈ decode i) ↔ i / 4 % 2 = 1 := by simp [decode]
  have h3 : ((3 : Fin 4) ∈ decode i) ↔ i / 8 % 2 = 1 := by simp [decode]
  rw [Fin.prod_univ_four, h0, h1, h2, h3]
  unfold maskProd88
  push_cast
  split_ifs <;> ring

noncomputable section

/-- Exact sweep block entry from `FirstCover.Rank.Packed.count` and 88-bit `rho`. -/
def sweepEntry (k : Fin 3) (b : Fin 11) (P : ℕ) (rho : Fin 4 → ℕ)
    (c h : Fin 30) (m : Fin 15) : ℚ :=
  let S := FirstCover.Tariff.support k b
  let n := Paths.radix b.val
  let c34 : Fin 34 := ⟨c.val, by omega⟩
  let h34 : Fin 34 := ⟨h.val, by omega⟩
  ((P ^ m.val : ℕ) : ℚ) *
    ((∑ R : FirstCover.Miss,
      ((FirstCover.Rank.Packed.count b S none c34 h34 m.val R : ℕ) : ℚ) *
      (∏ j : Fin 4, if j ∈ R then (rho j : ℚ) / 2^88 else 1)) /
    (FirstCover.Rank.denominator n c.val m.val none : ℚ))

theorem sweepEntry_nonneg (k : Fin 3) (b : Fin 11) (P : ℕ) (rho : Fin 4 → ℕ)
    (c h : Fin 30) (m : Fin 15) : 0 ≤ sweepEntry k b P rho c h m := by
  unfold sweepEntry
  dsimp only
  apply mul_nonneg (by positivity)
  apply div_nonneg _ (by positivity)
  refine sum_nonneg fun R _ => mul_nonneg (by positivity) (prod_nonneg fun j _ => ?_)
  split_ifs <;> positivity

/-- Concrete `SweepMatrix.Schedule` built from `SweepParams` per endpoint `e`. -/
def sweepSchedule (k : Fin 3) (params : ℕ → SweepParams) : SweepMatrix.Schedule where
  terminal e c :=
    if c.val < 13 then
      FirstCover.UnionLaw.guardPrice FirstCover.UnionLaw.guardCounts c.val (params e).guard
    else 0
  block e b :=
    SweepMatrix.byArrivals k b
      (sweepEntry k b ((params e).pAt b) ((params e).rhoAt b))
      (sweepEntry_nonneg k b ((params e).pAt b) ((params e).rhoAt b))

private theorem ceiling_lower (a d : ℕ) (hd : 0 < d) :
    ((ceiling a d - 1 : ℕ) : ℚ) / (2^320 : ℚ) ≤ (a : ℚ) / (d : ℚ) := by
  rw [div_le_div_iff₀ (by positivity) (by exact_mod_cast hd)]
  have hnat : (ceiling a d - 1) * d ≤ a * 2^320 := by
    unfold ceiling
    by_cases h0 : (a * 2^320 + (d - 1)) / d = 0
    · simp [h0]
    · have hmul : ((a * 2^320 + (d - 1)) / d) * d ≤ a * 2^320 + (d - 1) :=
        Nat.div_mul_le_self _ _
      have hsub : ((a * 2^320 + (d - 1)) / d - 1) * d + d =
          ((a * 2^320 + (d - 1)) / d) * d := by
        rw [← Nat.succ_mul, Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)]
      omega
  exact_mod_cast hnat

private theorem count_le_field_true (k : Fin 3) (b : Fin 11) (c h : Fin 30) (m : Fin 15)
    (ok : feasible b c h m) (i : ℕ) (hi : i < 16) :
    let o := selectBoxK k b none
    let S := FirstCover.Tariff.support k b
    let c34 : Fin 34 := ⟨c.val, by omega⟩
    let h34 : Fin 34 := ⟨h.val, by omega⟩
    ((FirstCover.Rank.Packed.count b S none c34 h34 m.val (decode i) : ℕ) : ℚ) /
      (FirstCover.Rank.denominator (Paths.radix b.val) c.val m.val none : ℚ) ≤
      (field o.T o.M true c.val h.val m.val i : ℚ) / (2^320 : ℚ) := by
  intro o S c34 h34
  have hval := supportedBookK k b none (fun _ h => Option.noConfusion h)
  have hsh := shapesK k b none
  have hc : c34.val < o.C := by
    rw [hsh.1]
    have hf := ok.1
    fin_cases b <;> dsimp [fromCount] at * <;> omega
  have hh : h34.val < o.H := by
    rw [hsh.2.1]
    have hf := ok.2.1
    fin_cases b <;> dsimp [toCount] at * <;> omega
  have hm : m.val < o.M := by
    rw [hval.1]
    have hf := ok.2.2.1
    fin_cases k <;> fin_cases b <;> simp [freeCount, FirstCover.Tariff.support, must] at * <;> omega
  have hup := ceiling_upper b S (fun _ => 0) none c34 h34 m.val (decode i)
  simp only [must, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Nat.sub_zero] at hup
  rw [← count_table b S (fun _ => 0) none c34 h34 m.val] at hup
  have hent := (hval.entry true c34 h34 m.val i hc hh hm hi).1
  exact hup.trans (div_le_div_of_nonneg_right (by exact_mod_cast hent) (by positivity))

private theorem field_false_le_count (k : Fin 3) (b : Fin 11) (c h : Fin 30) (m : Fin 15)
    (ok : feasible b c h m) (i : ℕ) (hi : i < 16) :
    let o := selectBoxK k b none
    let S := FirstCover.Tariff.support k b
    let c34 : Fin 34 := ⟨c.val, by omega⟩
    let h34 : Fin 34 := ⟨h.val, by omega⟩
    ((field o.T o.M false c.val h.val m.val i - 1 : ℕ) : ℚ) / (2^320 : ℚ) ≤
      ((FirstCover.Rank.Packed.count b S none c34 h34 m.val (decode i) : ℕ) : ℚ) /
        (FirstCover.Rank.denominator (Paths.radix b.val) c.val m.val none : ℚ) := by
  intro o S c34 h34
  have hval := supportedBookK k b none (fun _ h => Option.noConfusion h)
  have hsh := shapesK k b none
  have hc : c34.val < o.C := by
    rw [hsh.1]
    have hf := ok.1
    fin_cases b <;> dsimp [fromCount] at * <;> omega
  have hh : h34.val < o.H := by
    rw [hsh.2.1]
    have hf := ok.2.1
    fin_cases b <;> dsimp [toCount] at * <;> omega
  have hm : m.val < o.M := by
    rw [hval.1]
    have hf := ok.2.2.1
    fin_cases k <;> fin_cases b <;> simp [freeCount, FirstCover.Tariff.support, must] at * <;> omega
  have hent := (hval.entry false c34 h34 m.val i hc hh hm hi).1
  have hsub : field o.T o.M false c.val h.val m.val i - 1 ≤
      numerator b S none c34 h34 m.val (decode i) - 1 := Nat.sub_le_sub_right hent 1
  have hpos : 0 < FirstCover.Rank.denominator (Paths.radix b.val) c.val m.val none := by
    have hp := (Paths.limits b.val).1
    unfold FirstCover.Rank.denominator
    positivity
  exact (div_le_div_of_nonneg_right (by exact_mod_cast hsub) (by positivity)).trans
    (ceiling_lower _ _ hpos)

end

/-! ## Fast computable pure-`ℕ` backward DP at grid `2^200` -/

def sweepFromCount (b : ℕ) : ℕ :=
  if b = 0 then 30 else if b = 1 then 16 else 13

def sweepToCount (b : ℕ) : ℕ :=
  if b = 0 then 16 else 13

/-- Allowed arrival count range `[0, hi)` for `(k, b, bound, c, h)`. -/
def sweepMHi (k : Fin 3) (b : Fin 11) (bound c h : ℕ) : ℕ :=
  let o := selectBoxK k b none
  let cap := if b.val < 9 then bound + allowance k b else 29
  if c ≤ h + cap then min o.M (h + cap - c + 1) else 0

/-- Packed `2^1280` sum of `P^m * inflate T M up c h m` over `m ∈ [lo, hi)`. -/
def sweepTerms (T : ℕ → ℕ) (M : ℕ) (up : Bool) (P c h lo : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
    if n < lo then 0
    else sweepTerms T M up P c h lo n + P ^ n * inflate T M up c h n

/-- Sum of `P^m` over `m ∈ [lo, hi)` (for the `up = false` `-1` correction). -/
def powSum (P lo : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
    if n < lo then 0
    else powSum P lo n + P ^ n

/-- One backward DP layer `b` on state vector `v` (length 30, units `2^-200`). -/
def dpLayer (k : Fin 3) (b : Fin 11) (P : ℕ) (rho : Fin 4 → ℕ)
    (bound : ℕ) (up : Bool) (v : Array ℕ) : Array ℕ :=
  let o := selectBoxK k b none
  let m0 := maskProd88 rho 0
  let m1 := maskProd88 rho 1
  let m2 := maskProd88 rho 2
  let m3 := maskProd88 rho 3
  let m4 := maskProd88 rho 4
  let m5 := maskProd88 rho 5
  let m6 := maskProd88 rho 6
  let m7 := maskProd88 rho 7
  let m8 := maskProd88 rho 8
  let m9 := maskProd88 rho 9
  let m10 := maskProd88 rho 10
  let m11 := maskProd88 rho 11
  let m12 := maskProd88 rho 12
  let m13 := maskProd88 rho 13
  let m14 := maskProd88 rho 14
  let m15 := maskProd88 rho 15
  let ms : Fin 16 → ℕ
    | ⟨0, _⟩ => m0 | ⟨1, _⟩ => m1 | ⟨2, _⟩ => m2 | ⟨3, _⟩ => m3
    | ⟨4, _⟩ => m4 | ⟨5, _⟩ => m5 | ⟨6, _⟩ => m6 | ⟨7, _⟩ => m7
    | ⟨8, _⟩ => m8 | ⟨9, _⟩ => m9 | ⟨10, _⟩ => m10 | ⟨11, _⟩ => m11
    | ⟨12, _⟩ => m12 | ⟨13, _⟩ => m13 | ⟨14, _⟩ => m14 | ⟨15, _⟩ => m15
  let nC := sweepFromCount b.val
  let nH := sweepToCount b.val
  Array.ofFn (n := 30) fun c =>
    if c.val < nC then
      let acc := (List.range nH).foldl (fun (p : ℕ × ℕ) h =>
        let vh := v.getD h 0
        if vh = 0 then p
        else
          let lo := if h ≤ c.val then 0 else h - c.val
          let hi := sweepMHi k b bound c.val h
          if hi ≤ lo then p
          else
            let t := sweepTerms o.T o.M up P c.val h lo hi
            let ps := if up then 0 else powSum P lo hi
            (p.1 + vh * t, p.2 + vh * ps)) (0, 0)
      let total := (List.range 16).foldl (fun s i =>
        let lane := digit1280 acc.1 i
        let adj := if up then lane else lane - acc.2
        s + adj * ms ⟨i, by omega⟩) 0
      if up then (total + (2^672 - 1)) >>> 672 else total >>> 672
    else 0

/-- Initial terminal vector (length 30, units `2^-200`). -/
def dpTerm (g : ℕ) (up : Bool) : Array ℕ :=
  Array.ofFn (n := 30) fun c =>
    if c.val < 13 then Packed.terminal (if up then 1 else 0) c.val g else 0

/-- Check all 30 entries of `v` are `≤ 2^700` (so packed `2^1280` lanes never overflow). -/
def arrSafe (v : Array ℕ) : Bool :=
  (List.range 30).all fun h => v.getD h 0 ≤ 2^700

/-- Full 11-block backward DP from `b = 10` down to `b = 0`, returning `(allSafe, v)`. -/
def dpRunSafe (k : Fin 3) (sp : SweepParams) (bound : ℕ) (up : Bool) : Bool × Array ℕ :=
  let v11 := dpTerm sp.guard up
  let s11 := arrSafe v11
  let step (b : Fin 11) (st : Bool × Array ℕ) : Bool × Array ℕ :=
    let v' := dpLayer k b (sp.pAt b) (sp.rhoAt b) bound up st.2
    (st.1 && arrSafe v', v')
  step 0 (step 1 (step 2 (step 3 (step 4 (step 5
    (step 6 (step 7 (step 8 (step 9 (step 10 (s11, v11)))))))))))

/-- Binomial contraction of `vt - vb` at `(k, q)` in `ℕ`. -/
def contractDiff (k : Fin 3) (q : ℕ) (vt vb : Array ℕ) : ℕ :=
  let u1 := 16 * 2 ^ k.val - 1
  (List.range 30).foldl (fun acc c =>
    acc + fast q c * u1 ^ (q - c) * (vt.getD c 0 - vb.getD c 0)) 0

/-- Check one bracket: `P < 2048`, all intermediate DP vectors `≤ 2^700`, `vb ≤ vt`,
and return `(ok, contracted_nat)`. -/
def checkBracket (k : Fin 3) (q p e : ℕ) (sp : SweepParams) : Bool × ℕ :=
  let (st, vt) := dpRunSafe k sp e true
  let (sb, vb) := if e = 1 then (true, Array.replicate 30 0) else dpRunSafe k sp p false
  let okP := (List.range 11).all fun b => sp.P.getD b 0 < 2048
  let okV := (List.range 30).all fun c => vb.getD c 0 ≤ vt.getD c 0
  (okP && st && sb && okV, contractDiff k q vt vb)

def oldEndpoints : List (ℕ × ℕ) :=
  [(0, 1), (1, 2), (2, 3), (3, 5), (5, 8), (8, 13), (13, 20), (20, 29)]

/-- Sum the 8 brackets for one `(k, q)` row, returning `(allOk, rawNum)`. -/
def checkRowBrackets (k : Fin 3) (q : ℕ) (sps : List SweepParams) : Bool × ℕ :=
  (List.range 8).foldl (fun (acc : Bool × ℕ) idx =>
    let (p, e) := oldEndpoints.getD idx (0, 1)
    let sp := sps.getD idx ⟨[], [], 0⟩
    let (ok, num) := checkBracket k q p e sp
    (acc.1 && ok, acc.2 + num)) (true, 0)

/-! ## Soundness proofs connecting `dpRun` to `SweepMatrix.value` and `walk` -/

noncomputable section

private theorem sweepTerms_eq (T : ℕ → ℕ) (M : ℕ) (up : Bool) (P c h lo hi : ℕ) :
    sweepTerms T M up P c h lo hi =
      series 16 (2^1280) (fun i =>
        ∑ m ∈ Ico lo hi, P ^ m * field T M up c h m i) := by
  induction hi with
  | zero =>
    simp [sweepTerms, series]
  | succ n ih =>
    unfold sweepTerms
    split_ifs with hlt
    · have hem : Ico lo (n + 1) = ∅ := Ico_eq_empty (by omega)
      simp [hem, series]
    · rw [ih, inflate_eq, sum_Ico_succ_top (Nat.le_of_not_lt hlt)]
      simp only [series, add_mul, sum_add_distrib, mul_sum, mul_assoc]

private theorem powSum_eq (P lo hi : ℕ) :
    powSum P lo hi = ∑ m ∈ Ico lo hi, P ^ m := by
  induction hi with
  | zero => simp [powSum]
  | succ n ih =>
    unfold powSum
    split_ifs with hlt
    · rw [Ico_eq_empty (by omega), sum_empty]
    · rw [ih, sum_Ico_succ_top (Nat.le_of_not_lt hlt)]

private theorem foldl_add_range (f : ℕ → ℕ) (n init : ℕ) :
    (List.range n).foldl (fun s i => s + f i) init = init + ∑ i ∈ range n, f i := by
  induction n generalizing init with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih, sum_range_succ]
    omega

private theorem foldl_pair_range (f g : ℕ → ℕ) (n : ℕ) (init : ℕ × ℕ) :
    (List.range n).foldl (fun p h => (p.1 + f h, p.2 + g h)) init =
      (init.1 + ∑ h ∈ range n, f h, init.2 + ∑ h ∈ range n, g h) := by
  induction n generalizing init with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
    simp only [sum_range_succ, Prod.mk.injEq]
    omega

private theorem series_add (n B : ℕ) (f g : ℕ → ℕ) :
    series n B f + series n B g = series n B (fun i => f i + g i) := by
  simp only [series, add_mul, sum_add_distrib]

private theorem series_mul (n B a : ℕ) (f : ℕ → ℕ) :
    a * series n B f = series n B (fun i => a * f i) := by
  simp only [series, mul_sum, mul_assoc]

private theorem series_sum {ι : Type} (s : Finset ι) (n B : ℕ) (f : ι → ℕ → ℕ) :
    ∑ x ∈ s, series n B (f x) = series n B (fun i => ∑ x ∈ s, f x i) := by
  simp only [series, sum_mul]
  exact sum_comm

private theorem dpTerm_sound (g : ℕ) (up : Bool) (c : Fin 30) :
    (if up then
      (if c.val < 13 then FirstCover.UnionLaw.guardPrice FirstCover.UnionLaw.guardCounts c.val g else 0) ≤
        ((dpTerm g up).getD c.val 0 : ℚ) / (2^200 : ℚ)
    else
      ((dpTerm g up).getD c.val 0 : ℚ) / (2^200 : ℚ) ≤
        (if c.val < 13 then FirstCover.UnionLaw.guardPrice FirstCover.UnionLaw.guardCounts c.val g else 0)) ∧
    (dpTerm g up).getD c.val 0 ≤ 2^200 := by
  have hget : (dpTerm g up).getD c.val 0 =
      if c.val < 13 then Packed.terminal (if up then 1 else 0) c.val g else 0 := by
    simp [dpTerm, Array.getD, c.isLt]
  rw [hget]
  constructor
  · cases up <;> dsimp only
    · split_ifs with hc
      · exact Packed.terminal_left c.val g hc
      · simp
    · split_ifs with hc
      · exact Packed.terminal_right c.val g hc
      · simp
  · split_ifs with hc
    · have hle : (Packed.terminal (if up then 1 else 0) c.val g : ℚ) / (2^200 : ℚ) ≤ 1 := by
        cases up
        · exact (Packed.terminal_left c.val g hc).trans (min_le_left _ _)
        · have hgp : FirstCover.UnionLaw.guardPrice FirstCover.UnionLaw.guardCounts c.val g ≤ 1 :=
            min_le_left _ _
          have hden : 0 < Packed.den c.val := Packed.den_pos c.val
          have hnum := Packed.numerator_eq c.val g hc
          have hle_den : Packed.numerator c.val g ≤ Packed.den c.val := by
            have : (Packed.numerator c.val g : ℚ) ≤ (Packed.den c.val : ℚ) := by
              rw [← hnum]
              exact (mul_le_mul_of_nonneg_right hgp (by positivity)).trans (by rw [one_mul])
            exact_mod_cast this
          have hterm : Packed.terminal 1 c.val g ≤ 2^200 := by
            unfold Packed.terminal
            dsimp only
            rw [Nat.div_le_iff_le_mul_add_pred hden]
            have : Packed.numerator c.val g * 2^200 ≤ Packed.den c.val * 2^200 :=
              Nat.mul_le_mul_right _ hle_den
            omega
          exact (div_le_one (by positivity)).mpr (by exact_mod_cast hterm)
      have : (Packed.terminal (if up then 1 else 0) c.val g : ℚ) ≤ (2^200 : ℚ) :=
        (div_le_one (by positivity)).mp hle
      exact_mod_cast this
    · exact Nat.zero_le _

private theorem lane_bound_lt (k : Fin 3) (b : Fin 11) (P : ℕ) (hP : P < 2048)
    (up : Bool) (v : Array ℕ) (hv : ∀ h < 30, v.getD h 0 ≤ 2^700)
    (c : ℕ) (hc : c < sweepFromCount b.val) (bound i : ℕ) (hi : i < 16) :
    let o := selectBoxK k b none
    (∑ h ∈ range (sweepToCount b.val),
      v.getD h 0 * ∑ m ∈ Ico (if h ≤ c then 0 else h - c) (sweepMHi k b bound c h),
        P ^ m * field o.T o.M up c h m i) < 2^1280 := by
  intro o
  have hval := supportedBookK k b none (fun _ h => Option.noConfusion h)
  have hsh := shapesK k b none
  have hcO : c < o.C := by
    rw [hsh.1]
    fin_cases b <;> dsimp [fromCount, sweepFromCount] at * <;> omega
  have hM15 : o.M ≤ 15 := by
    rw [hval.1]
    fin_cases k <;> fin_cases b <;> simp [freeCount, FirstCover.Tariff.support, must]
  have hstep : ∀ h ∈ range (sweepToCount b.val),
      v.getD h 0 * ∑ m ∈ Ico (if h ≤ c then 0 else h - c) (sweepMHi k b bound c h),
        P ^ m * field o.T o.M up c h m i ≤ 2^700 * (2 * 2^328) := by
    intro h hh
    have hhLt : h < sweepToCount b.val := mem_range.mp hh
    have hh30 : h < 30 := by
      fin_cases b <;> dsimp [sweepToCount] at hhLt <;> omega
    have hhO : h < o.H := by
      rw [hsh.2.1]
      fin_cases b <;> dsimp [toCount, sweepToCount] at * <;> omega
    refine Nat.mul_le_mul (hv h hh30) ?_
    have hsub : Ico (if h ≤ c then 0 else h - c) (sweepMHi k b bound c h) ⊆ range 15 := by
      intro m hm
      have hhi := (mem_Ico.mp hm).2
      have : sweepMHi k b bound c h ≤ o.M := by
        unfold sweepMHi; split_ifs <;> omega
      exact mem_range.mpr (by omega)
    calc
      ∑ m ∈ Ico (if h ≤ c then 0 else h - c) (sweepMHi k b bound c h),
          P ^ m * field o.T o.M up c h m i
        ≤ ∑ m ∈ Ico (if h ≤ c then 0 else h - c) (sweepMHi k b bound c h),
            2048 ^ m * (2 * cap m) := by
          refine sum_le_sum fun m hm => ?_
          have hmO : m < o.M := by
            have hhi := (mem_Ico.mp hm).2
            have : sweepMHi k b bound c h ≤ o.M := by
              unfold sweepMHi; split_ifs <;> omega
            omega
          have hfe := (hval.entry up ⟨c, by omega⟩ ⟨h, by omega⟩ m i hcO hhO hmO hi).2
          exact Nat.mul_le_mul (Nat.pow_le_pow_left hP.le m) hfe
      _ ≤ ∑ m ∈ range 15, 2048 ^ m * (2 * cap m) :=
          sum_le_sum_of_subset hsub
      _ = 2 * ∑ m ∈ range 15, 2048 ^ m * cap m := by
          rw [mul_sum]
          exact sum_congr rfl fun m _ => by ring
      _ ≤ 2 * 2^328 := Nat.mul_le_mul_left 2 cap_sum.le
  calc
    (∑ h ∈ range (sweepToCount b.val), _)
      ≤ ∑ _h ∈ range (sweepToCount b.val), (2^700 * (2 * 2^328)) := sum_le_sum hstep
    _ = sweepToCount b.val * (2^700 * (2 * 2^328)) := by simp
    _ ≤ 16 * (2^700 * (2 * 2^328)) := by
      have : sweepToCount b.val ≤ 16 := by unfold sweepToCount; split_ifs <;> omega
      exact Nat.mul_le_mul_right _ this
    _ < 2^1280 := by norm_num

/-- Core soundness of one backward DP layer `dpLayer` against `act (matrix (splitBlock p e B) up)`. -/
theorem dpLayer_sound (k : Fin 3) (b : Fin 11) (P : ℕ) (hP : P < 2048) (rho : Fin 4 → ℕ)
    (p e : ℕ) (hpe : p ≤ e) (up : Bool)
    (v : Array ℕ) (hv : ∀ h < 30, v.getD h 0 ≤ 2^700)
    (w : Fin 30 → ℚ)
    (hw : ∀ h : Fin 30, if up then w h ≤ (v.getD h.val 0 : ℚ) / 2^200
                        else (v.getD h.val 0 : ℚ) / 2^200 ≤ w h)
    (c : Fin 30) :
    let B := SweepMatrix.byArrivals k b (sweepEntry k b P rho) (sweepEntry_nonneg k b P rho)
    let bound := if up then e else p
    let out := dpLayer k b P rho bound up v
    if up then
      act (matrix (splitBlock p e B) true) w c ≤ (out.getD c.val 0 : ℚ) / 2^200
    else
      (out.getD c.val 0 : ℚ) / 2^200 ≤ act (matrix (splitBlock p e B) false) w c := by
  intro B bound out
  let o := selectBoxK k b none
  have hval := supportedBookK k b none (fun _ h => Option.noConfusion h)
  have hM : o.M = if b.val = 0 then 1 else 15 := by
    rw [hval.1]
    fin_cases k <;> fin_cases b <;> decide
  have hout : out.getD c.val 0 =
      if c.val < sweepFromCount b.val then
        let acc := (List.range (sweepToCount b.val)).foldl (fun (q : ℕ × ℕ) h =>
          let vh := v.getD h 0
          if vh = 0 then q
          else
            let lo := if h ≤ c.val then 0 else h - c.val
            let hi := sweepMHi k b bound c.val h
            if hi ≤ lo then q
            else
              let t := sweepTerms o.T o.M up P c.val h lo hi
              let ps := if up then 0 else powSum P lo hi
              (q.1 + vh * t, q.2 + vh * ps)) (0, 0)
        let total := (List.range 16).foldl (fun s i =>
          let lane := digit1280 acc.1 i
          let adj := if up then lane else lane - acc.2
          s + adj * maskProd88 rho i) 0
        if up then (total + (2^672 - 1)) >>> 672 else total >>> 672
      else 0 := by
    have hms : ∀ i < 16,
        (match (⟨i, by omega⟩ : Fin 16) with
          | ⟨0, _⟩ => maskProd88 rho 0 | ⟨1, _⟩ => maskProd88 rho 1
          | ⟨2, _⟩ => maskProd88 rho 2 | ⟨3, _⟩ => maskProd88 rho 3
          | ⟨4, _⟩ => maskProd88 rho 4 | ⟨5, _⟩ => maskProd88 rho 5
          | ⟨6, _⟩ => maskProd88 rho 6 | ⟨7, _⟩ => maskProd88 rho 7
          | ⟨8, _⟩ => maskProd88 rho 8 | ⟨9, _⟩ => maskProd88 rho 9
          | ⟨10, _⟩ => maskProd88 rho 10 | ⟨11, _⟩ => maskProd88 rho 11
          | ⟨12, _⟩ => maskProd88 rho 12 | ⟨13, _⟩ => maskProd88 rho 13
          | ⟨14, _⟩ => maskProd88 rho 14 | ⟨15, _⟩ => maskProd88 rho 15) =
          maskProd88 rho i := by
      intro i hi
      interval_cases i <;> rfl
    simp only [out, dpLayer, Array.getD, c.isLt, ↓reduceDIte]
    split_ifs with hc
    · congr 2
      have hfold : ∀ (init : ℕ) (n : ℕ) (hn : n ≤ 16),
          (List.range n).foldl (fun s i =>
            let lane := digit1280 _ i
            let adj := if up then lane else lane - _
            s + adj * (match (⟨i, by omega⟩ : Fin 16) with
              | ⟨0, _⟩ => maskProd88 rho 0 | ⟨1, _⟩ => maskProd88 rho 1
              | ⟨2, _⟩ => maskProd88 rho 2 | ⟨3, _⟩ => maskProd88 rho 3
              | ⟨4, _⟩ => maskProd88 rho 4 | ⟨5, _⟩ => maskProd88 rho 5
              | ⟨6, _⟩ => maskProd88 rho 6 | ⟨7, _⟩ => maskProd88 rho 7
              | ⟨8, _⟩ => maskProd88 rho 8 | ⟨9, _⟩ => maskProd88 rho 9
              | ⟨10, _⟩ => maskProd88 rho 10 | ⟨11, _⟩ => maskProd88 rho 11
              | ⟨12, _⟩ => maskProd88 rho 12 | ⟨13, _⟩ => maskProd88 rho 13
              | ⟨14, _⟩ => maskProd88 rho 14 | ⟨15, _⟩ => maskProd88 rho 15)) init =
          (List.range n).foldl (fun s i =>
            let lane := digit1280 _ i
            let adj := if up then lane else lane - _
            s + adj * maskProd88 rho i) init := by
        intro init n hn
        induction n generalizing init with
        | zero => rfl
        | succ n ih =>
          rw [List.range_succ, List.foldl_append, List.foldl_append,
            List.foldl_cons, List.foldl_cons, List.foldl_nil, List.foldl_nil,
            ih init (by omega), hms n (by omega)]
      exact hfold 0 16 le_rfl
    · rfl
  -- Step 1: When c ≥ sweepFromCount b.val, matrix entry is 0 for all h.
  by_cases hc : c.val < sweepFromCount b.val
  · -- Main case: c < sweepFromCount b.val
    -- Express acc.1 and acc.2 as exact Finset sums.
    have hacc :
        (List.range (sweepToCount b.val)).foldl (fun (q : ℕ × ℕ) h =>
          let vh := v.getD h 0
          if vh = 0 then q
          else
            let lo := if h ≤ c.val then 0 else h - c.val
            let hi := sweepMHi k b bound c.val h
            if hi ≤ lo then q
            else
              let t := sweepTerms o.T o.M up P c.val h lo hi
              let ps := if up then 0 else powSum P lo hi
              (q.1 + vh * t, q.2 + vh * ps)) (0, 0) =
        (series 16 (2^1280) (fun i =>
            ∑ h ∈ range (sweepToCount b.val), v.getD h 0 *
              ∑ m ∈ Ico (if h ≤ c.val then 0 else h - c.val) (sweepMHi k b bound c.val h),
                P ^ m * field o.T o.M up c.val h m i),
          if up then 0 else
            ∑ h ∈ range (sweepToCount b.val), v.getD h 0 *
              ∑ m ∈ Ico (if h ≤ c.val then 0 else h - c.val) (sweepMHi k b bound c.val h),
                P ^ m) := by
      have hstep_eq : ∀ (q : ℕ × ℕ) (h : ℕ),
          (let vh := v.getD h 0
           if vh = 0 then q
           else
             let lo := if h ≤ c.val then 0 else h - c.val
             let hi := sweepMHi k b bound c.val h
             if hi ≤ lo then q
             else
               let t := sweepTerms o.T o.M up P c.val h lo hi
               let ps := if up then 0 else powSum P lo hi
               (q.1 + vh * t, q.2 + vh * ps)) =
          (q.1 + v.getD h 0 * sweepTerms o.T o.M up P c.val h
              (if h ≤ c.val then 0 else h - c.val) (sweepMHi k b bound c.val h),
           q.2 + if up then 0 else v.getD h 0 * powSum P
              (if h ≤ c.val then 0 else h - c.val) (sweepMHi k b bound c.val h)) := by
        intro q h
        dsimp only
        split_ifs with h0 hle
        · simp [h0]
        · rw [sweepTerms_eq, powSum_eq, Ico_eq_empty (by omega)]
          simp [series]
        · cases up <;> simp
      have hfold_congr : ∀ (n : ℕ) (init : ℕ × ℕ),
          (List.range n).foldl (fun (q : ℕ × ℕ) h =>
            let vh := v.getD h 0
            if vh = 0 then q
            else
              let lo := if h ≤ c.val then 0 else h - c.val
              let hi := sweepMHi k b bound c.val h
              if hi ≤ lo then q
              else
                let t := sweepTerms o.T o.M up P c.val h lo hi
                let ps := if up then 0 else powSum P lo hi
                (q.1 + vh * t, q.2 + vh * ps)) init =
          (List.range n).foldl (fun (q : ℕ × ℕ) h =>
            (q.1 + v.getD h 0 * sweepTerms o.T o.M up P c.val h
                (if h ≤ c.val then 0 else h - c.val) (sweepMHi k b bound c.val h),
             q.2 + if up then 0 else v.getD h 0 * powSum P
                (if h ≤ c.val then 0 else h - c.val) (sweepMHi k b bound c.val h))) init := by
        intro n init
        induction n generalizing init with
        | zero => rfl
        | succ n ih =>
          rw [List.range_succ, List.foldl_append, List.foldl_append,
            List.foldl_cons, List.foldl_cons, List.foldl_nil, List.foldl_nil,
            ih, hstep_eq]
      rw [hfold_congr, foldl_pair_range]
      simp only [zero_add]
      apply Prod.ext
      · simp_rw [sweepTerms_eq, series_mul, series_sum]
      · cases up
        · simp only [Bool.false_eq_true, ↓reduceIte]
          simp_rw [powSum_eq]
        · simp
    -- Unpack digit1280 acc.1 i using extract_series + lane_bound_lt
    have hdigit : ∀ i < 16,
        digit1280 (series 16 (2^1280) (fun i =>
            ∑ h ∈ range (sweepToCount b.val), v.getD h 0 *
              ∑ m ∈ Ico (if h ≤ c.val then 0 else h - c.val) (sweepMHi k b bound c.val h),
                P ^ m * field o.T o.M up c.val h m i)) i =
        ∑ h ∈ range (sweepToCount b.val), v.getD h 0 *
          ∑ m ∈ Ico (if h ≤ c.val then 0 else h - c.val) (sweepMHi k b bound c.val h),
            P ^ m * field o.T o.M up c.val h m i := by
      intro i hi
      rw [digit1280_eq]
      exact extract_series 16 (2^1280) _ (fun j hj => lane_bound_lt k b P hP up v hv c.val hc bound j hj) i hi
    -- Characterize the `m` filter in `matrix (splitBlock p e B) up c h`
    have hm_iff : ∀ (h : Fin 30) (m : Fin 15),
        (feasible b c h m ∧ c.val + m.val ≤ h.val +
          (if b.val < 9 then bound + allowance k b else 29)) ↔
        (h.val < sweepToCount b.val ∧
          m.val ∈ Ico (if h.val ≤ c.val then 0 else h.val - c.val) (sweepMHi k b bound c.val h.val)) := by
      intro h m
      simp only [feasible, sweepToCount, sweepFromCount, sweepMHi, mem_Ico, hM] at *
      fin_cases b <;> dsimp only at * <;> omega
    -- Rewrite `act` via `act_mono` and `matrix_entry` + `capped_arrivals`
    have hmat_eq : ∀ h : Fin 30,
        matrix (splitBlock p e B) up c h =
          if h.val < sweepToCount b.val then
            ∑ m ∈ Ico (if h.val ≤ c.val then 0 else h.val - c.val) (sweepMHi k b bound c.val h.val),
              if hm : m < 15 then sweepEntry k b P rho c h ⟨m, hm⟩ else 0
          else 0 := by
      intro h
      rw [matrix_entry B p e hpe up c h, capped_arrivals]
      change (∑ m : Fin 15, if feasible b c h m ∧ c.val + m.val ≤ h.val +
          (if b.val < 9 then bound + allowance k b else 29) then sweepEntry k b P rho c h m else 0) = _
      simp_rw [hm_iff h]
      by_cases hh : h.val < sweepToCount b.val
      · simp only [hh, true_and, ↓reduceIte]
        rw [Fin.sum_univ_eq_sum_range (fun m =>
          if m ∈ Ico (if h.val ≤ c.val then 0 else h.val - c.val) (sweepMHi k b bound c.val h.val)
          then if hm : m < 15 then sweepEntry k b P rho c h ⟨m, hm⟩ else 0 else 0) 15]
        have hsub : Ico (if h.val ≤ c.val then 0 else h.val - c.val) (sweepMHi k b bound c.val h.val) ⊆ range 15 := by
          intro m hm
          have : sweepMHi k b bound c.val h.val ≤ o.M := by unfold sweepMHi; split_ifs <;> omega
          have := (mem_Ico.mp hm).2
          rw [hM] at this; split_ifs at this <;> exact mem_range.mpr (by omega)
        rw [← sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub]
        refine sum_congr rfl fun m hm => ?_
        have h15 : m < 15 := mem_range.mp (hsub hm)
        simp [h15]
      · simp [hh]
    -- Now split on `up = true` vs `up = false`
    cases up
    · -- up = false (lower bound)
      dsimp only at *
      rw [hout, if_pos hc, hacc]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [foldl_add_range, zero_add]
      have hsum_eq : (∑ i ∈ range 16,
          (digit1280 (series 16 (2^1280) (fun i =>
              ∑ h ∈ range (sweepToCount b.val), v.getD h 0 *
                ∑ m ∈ Ico (if h ≤ c.val then 0 else h - c.val) (sweepMHi k b bound c.val h),
                  P ^ m * field o.T o.M false c.val h m i)) i -
            ∑ h ∈ range (sweepToCount b.val), v.getD h 0 *
              ∑ m ∈ Ico (if h ≤ c.val then 0 else h - c.val) (sweepMHi k b bound c.val h), P ^ m) *
          maskProd88 rho i) =
        ∑ i ∈ range 16,
          ((∑ h ∈ range (sweepToCount b.val), v.getD h 0 *
              ∑ m ∈ Ico (if h ≤ c.val then 0 else h - c.val) (sweepMHi k b bound c.val h),
                P ^ m * field o.T o.M false c.val h m i) -
            ∑ h ∈ range (sweepToCount b.val), v.getD h 0 *
              ∑ m ∈ Ico (if h ≤ c.val then 0 else h - c.val) (sweepMHi k b bound c.val h), P ^ m) *
          maskProd88 rho i :=
        sum_congr rfl fun i hi => by rw [hdigit i (mem_range.mp hi)]
      rw [hsum_eq]
      -- Step A: `total >>> 672 / 2^200 ≤ total / (2^672 * 2^200)`
      have hshift : (((_ >>> 672 : ℕ) : ℚ) / (2^200 : ℚ)) ≤
          ((∑ i ∈ range 16,
            ((∑ h ∈ range (sweepToCount b.val), v.getD h 0 *
                ∑ m ∈ Ico (if h ≤ c.val then 0 else h - c.val) (sweepMHi k b bound c.val h),
                  P ^ m * field o.T o.M false c.val h m i) -
              ∑ h ∈ range (sweepToCount b.val), v.getD h 0 *
                ∑ m ∈ Ico (if h ≤ c.val then 0 else h - c.val) (sweepMHi k b bound c.val h), P ^ m) *
            maskProd88 rho i : ℕ) : ℚ) / (2^672 * 2^200 : ℚ) := by
        rw [Nat.shiftRight_eq_div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
        have hdiv : (_ / 2^672) * 2^672 ≤ _ := Nat.div_mul_le_self _ _
        have : ((_ / 2^672 : ℕ) : ℚ) * (2^672 * 2^200 : ℚ) =
            (((_ / 2^672) * 2^672 : ℕ) : ℚ) * (2^200 : ℚ) := by push_cast; ring
        rw [this]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hdiv) (by positivity)
      refine hshift.trans ?_
      -- Step B: For each lane i, (∑_h v_h * ∑_m P^m * f_{h,m,i}) - (∑_h v_h * ∑_m P^m) ≤ ∑_h v_h * ∑_m P^m * (f_{h,m,i} - 1)
      have hsub_le : ∀ i ∈ range 16,
          (∑ h ∈ range (sweepToCount b.val), v.getD h 0 *
              ∑ m ∈ Ico (if h ≤ c.val then 0 else h - c.val) (sweepMHi k b bound c.val h),
                P ^ m * field o.T o.M false c.val h m i) -
            (∑ h ∈ range (sweepToCount b.val), v.getD h 0 *
              ∑ m ∈ Ico (if h ≤ c.val then 0 else h - c.val) (sweepMHi k b bound c.val h), P ^ m) ≤
          ∑ h ∈ range (sweepToCount b.val), v.getD h 0 *
              ∑ m ∈ Ico (if h ≤ c.val then 0 else h - c.val) (sweepMHi k b bound c.val h),
                P ^ m * (field o.T o.M false c.val h m i - 1) := by
        intro i _
        apply Nat.sub_le_of_le_add
        rw [← sum_add_distrib]
        refine sum_le_sum fun h _ => ?_
        rw [← mul_add]
        refine Nat.mul_le_mul_left _ ?_
        rw [← sum_add_distrib]
        refine sum_le_sum fun m _ => ?_
        have : field o.T o.M false c.val h m i ≤ (field o.T o.M false c.val h m i - 1) + 1 := by omega
        calc P ^ m * field o.T o.M false c.val h m i
            ≤ P ^ m * ((field o.T o.M false c.val h m i - 1) + 1) := Nat.mul_le_mul_left _ this
          _ = P ^ m * (field o.T o.M false c.val h m i - 1) + P ^ m := by ring
      have hnat_le : (∑ i ∈ range 16,
            ((∑ h ∈ range (sweepToCount b.val), v.getD h 0 *
                ∑ m ∈ Ico (if h ≤ c.val then 0 else h - c.val) (sweepMHi k b bound c.val h),
                  P ^ m * field o.T o.M false c.val h m i) -
              ∑ h ∈ range (sweepToCount b.val), v.getD h 0 *
                ∑ m ∈ Ico (if h ≤ c.val then 0 else h - c.val) (sweepMHi k b bound c.val h), P ^ m) *
            maskProd88 rho i) ≤
          ∑ h ∈ range (sweepToCount b.val), v.getD h 0 *
            ∑ m ∈ Ico (if h ≤ c.val then 0 else h - c.val) (sweepMHi k b bound c.val h),
              P ^ m * ∑ i ∈ range 16, (field o.T o.M false c.val h m i - 1) * maskProd88 rho i := by
        calc _ ≤ ∑ i ∈ range 16,
              (∑ h ∈ range (sweepToCount b.val), v.getD h 0 *
                ∑ m ∈ Ico (if h ≤ c.val then 0 else h - c.val) (sweepMHi k b bound c.val h),
                  P ^ m * (field o.T o.M false c.val h m i - 1)) * maskProd88 rho i :=
              sum_le_sum fun i hi => Nat.mul_le_mul_right _ (hsub_le i hi)
          _ = _ := by
              simp_rw [sum_mul, mul_sum]
              rw [sum_comm]
              refine sum_congr rfl fun h _ => ?_
              rw [sum_comm]
              refine sum_congr rfl fun m _ => ?_
              refine sum_congr rfl fun i _ => by ring
      refine (div_le_div_of_nonneg_right (by exact_mod_cast hnat_le) (by positivity)).trans ?_
      -- Step C: Compare with `act (matrix (splitBlock p e B) false) w c`
      refine le_trans ?_ (act_mono (splitBlock p e B) false (fun h => by simpa using hw h) c)
      unfold act
      simp_rw [hmat_eq]
      have h30 : sweepToCount b.val ≤ 30 := by unfold sweepToCount; split_ifs <;> omega
      rw [Fin.sum_univ_eq_sum_range (fun h =>
        (if h < sweepToCount b.val then
          ∑ m ∈ Ico (if h ≤ c.val then 0 else h - c.val) (sweepMHi k b bound c.val h),
            if hm : m < 15 then
              if hh : h < 30 then sweepEntry k b P rho c ⟨h, hh⟩ ⟨m, hm⟩ else 0
            else 0
        else 0) * ((v.getD h 0 : ℚ) / 2^200)) 30]
      simp_rw [ite_mul, zero_mul, ← sum_filter]
      have hfilt : (range 30).filter (fun h => h < sweepToCount b.val) = range (sweepToCount b.val) := by
        ext h; simp only [mem_filter, mem_range]; omega
      rw [hfilt]
      push_cast
      rw [sum_div]
      refine sum_le_sum fun h hh => ?_
      have hhLt : h < sweepToCount b.val := mem_range.mp hh
      have hh30 : h < 30 := lt_of_lt_of_le hhLt h30
      rw [mul_div_assoc, mul_comm ((v.getD h 0 : ℚ)), mul_comm _ ((v.getD h 0 : ℚ) / 2^200)]
      have hdiv_eq : (∑ m ∈ Ico (if h ≤ c.val then 0 else h - c.val) (sweepMHi k b bound c.val h),
            ((P ^ m : ℕ) : ℚ) * ∑ i ∈ range 16, ((field o.T o.M false c.val h m i - 1 : ℕ) : ℚ) *
              (maskProd88 rho i : ℚ)) * (v.getD h 0 : ℚ) / (2^672 * 2^200 : ℚ) =
          ((v.getD h 0 : ℚ) / 2^200) *
            ∑ m ∈ Ico (if h ≤ c.val then 0 else h - c.val) (sweepMHi k b bound c.val h),
              ((P ^ m : ℕ) : ℚ) * ∑ i ∈ range 16,
                (((field o.T o.M false c.val h m i - 1 : ℕ) : ℚ) / 2^320) *
                ((maskProd88 rho i : ℚ) / 2^352) := by
        simp_rw [← mul_div_mul_comm, ← sum_div, ← mul_div_assoc]
        ring
      rw [hdiv_eq]
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun m hm => ?_) (by positivity)
      have hm15 : m < 15 := by
        have : sweepMHi k b bound c.val h ≤ o.M := by unfold sweepMHi; split_ifs <;> omega
        have := (mem_Ico.mp hm).2; rw [hM] at this; split_ifs at this <;> omega
      simp only [hm15, hh30, ↓reduceDIte]
      have hfeas : feasible b c ⟨h, hh30⟩ ⟨m, hm15⟩ :=
        ((hm_iff ⟨h, hh30⟩ ⟨m, hm15⟩).mpr ⟨hhLt, hm⟩).1
      unfold sweepEntry
      dsimp only
      rw [div_eq_mul_inv, mul_comm _ (_⁻¹), ← mul_assoc, mul_comm (_⁻¹), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [masks_sum, mul_sum]
      refine sum_le_sum fun i hi => ?_
      rw [maskProd88_eq]
      have hfl := field_false_le_count k b c ⟨h, hh30⟩ ⟨m, hm15⟩ hfeas i (mem_range.mp hi)
      rw [← div_eq_mul_inv] at *
      rw [← mul_div_right_comm]
      exact mul_le_mul_of_nonneg_right hfl (by positivity)
    · -- up = true (upper bound)
      dsimp only at *
      rw [hout, if_pos hc, hacc]
      simp only [↓reduceIte]
      rw [foldl_add_range, zero_add]
      have hsum_eq : (∑ i ∈ range 16,
          digit1280 (series 16 (2^1280) (fun i =>
              ∑ h ∈ range (sweepToCount b.val), v.getD h 0 *
                ∑ m ∈ Ico (if h ≤ c.val then 0 else h - c.val) (sweepMHi k b bound c.val h),
                  P ^ m * field o.T o.M true c.val h m i)) i *
          maskProd88 rho i) =
        ∑ h ∈ range (sweepToCount b.val), v.getD h 0 *
          ∑ m ∈ Ico (if h ≤ c.val then 0 else h - c.val) (sweepMHi k b bound c.val h),
            P ^ m * ∑ i ∈ range 16, field o.T o.M true c.val h m i * maskProd88 rho i := by
        calc _ = ∑ i ∈ range 16,
              (∑ h ∈ range (sweepToCount b.val), v.getD h 0 *
                ∑ m ∈ Ico (if h ≤ c.val then 0 else h - c.val) (sweepMHi k b bound c.val h),
                  P ^ m * field o.T o.M true c.val h m i) * maskProd88 rho i :=
              sum_congr rfl fun i hi => by rw [hdigit i (mem_range.mp hi)]
          _ = _ := by
              simp_rw [sum_mul, mul_sum]
              rw [sum_comm]
              refine sum_congr rfl fun h _ => ?_
              rw [sum_comm]
              refine sum_congr rfl fun m _ => ?_
              refine sum_congr rfl fun i _ => by ring
      rw [hsum_eq]
      -- Step A: `act ≤ ∑_h (v_h / 2^200) * ∑_m ... ≤ total / (2^672 * 2^200)`
      refine (act_mono (splitBlock p e B) true (fun h => by simpa using hw h) c).trans ?_
      have hceil :
          ((∑ h ∈ range (sweepToCount b.val), v.getD h 0 *
              ∑ m ∈ Ico (if h ≤ c.val then 0 else h - c.val) (sweepMHi k b bound c.val h),
                P ^ m * ∑ i ∈ range 16, field o.T o.M true c.val h m i * maskProd88 rho i : ℕ) : ℚ) /
            (2^672 * 2^200 : ℚ) ≤
          ((((∑ h ∈ range (sweepToCount b.val), v.getD h 0 *
              ∑ m ∈ Ico (if h ≤ c.val then 0 else h - c.val) (sweepMHi k b bound c.val h),
                P ^ m * ∑ i ∈ range 16, field o.T o.M true c.val h m i * maskProd88 rho i) +
              (2^672 - 1)) >>> 672 : ℕ) : ℚ) / (2^200 : ℚ) := by
        rw [Nat.shiftRight_eq_div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
        have hnat : ∀ N : ℕ, N ≤ ((N + (2^672 - 1)) / 2^672) * 2^672 := by
          intro N
          have hr := Nat.mod_lt (N + (2^672 - 1)) (by positivity : 0 < 2^672)
          have hd := Nat.div_add_mod (N + (2^672 - 1)) (2^672)
          rw [mul_comm] at hd
          omega
        have : (((_ + (2^672 - 1)) / 2^672 : ℕ) : ℚ) * (2^672 * 2^200 : ℚ) =
            ((((_ + (2^672 - 1)) / 2^672) * 2^672 : ℕ) : ℚ) * (2^200 : ℚ) := by push_cast; ring
        rw [this]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hnat _) (by positivity)
      refine le_trans ?_ hceil
      unfold act
      simp_rw [hmat_eq]
      have h30 : sweepToCount b.val ≤ 30 := by unfold sweepToCount; split_ifs <;> omega
      rw [Fin.sum_univ_eq_sum_range (fun h =>
        (if h < sweepToCount b.val then
          ∑ m ∈ Ico (if h ≤ c.val then 0 else h - c.val) (sweepMHi k b bound c.val h),
            if hm : m < 15 then
              if hh : h < 30 then sweepEntry k b P rho c ⟨h, hh⟩ ⟨m, hm⟩ else 0
            else 0
        else 0) * ((v.getD h 0 : ℚ) / 2^200)) 30]
      simp_rw [ite_mul, zero_mul, ← sum_filter]
      have hfilt : (range 30).filter (fun h => h < sweepToCount b.val) = range (sweepToCount b.val) := by
        ext h; simp only [mem_filter, mem_range]; omega
      rw [hfilt]
      push_cast
      rw [sum_div]
      refine sum_le_sum fun h hh => ?_
      have hhLt : h < sweepToCount b.val := mem_range.mp hh
      have hh30 : h < 30 := lt_of_lt_of_le hhLt h30
      rw [mul_div_assoc, mul_comm ((v.getD h 0 : ℚ)), mul_comm _ ((v.getD h 0 : ℚ) / 2^200)]
      have hdiv_eq : (∑ m ∈ Ico (if h ≤ c.val then 0 else h - c.val) (sweepMHi k b bound c.val h),
            ((P ^ m : ℕ) : ℚ) * ∑ i ∈ range 16, (field o.T o.M true c.val h m i : ℚ) *
              (maskProd88 rho i : ℚ)) * (v.getD h 0 : ℚ) / (2^672 * 2^200 : ℚ) =
          ((v.getD h 0 : ℚ) / 2^200) *
            ∑ m ∈ Ico (if h ≤ c.val then 0 else h - c.val) (sweepMHi k b bound c.val h),
              ((P ^ m : ℕ) : ℚ) * ∑ i ∈ range 16,
                ((field o.T o.M true c.val h m i : ℚ) / 2^320) *
                ((maskProd88 rho i : ℚ) / 2^352) := by
        simp_rw [← mul_div_mul_comm, ← sum_div, ← mul_div_assoc]
        ring
      rw [hdiv_eq]
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun m hm => ?_) (by positivity)
      have hm15 : m < 15 := by
        have : sweepMHi k b bound c.val h ≤ o.M := by unfold sweepMHi; split_ifs <;> omega
        have := (mem_Ico.mp hm).2; rw [hM] at this; split_ifs at this <;> omega
      simp only [hm15, hh30, ↓reduceDIte]
      have hfeas : feasible b c ⟨h, hh30⟩ ⟨m, hm15⟩ :=
        ((hm_iff ⟨h, hh30⟩ ⟨m, hm15⟩).mpr ⟨hhLt, hm⟩).1
      unfold sweepEntry
      dsimp only
      rw [div_eq_mul_inv, mul_comm _ (_⁻¹), ← mul_assoc, mul_comm (_⁻¹), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [masks_sum, mul_sum]
      refine sum_le_sum fun i hi => ?_
      rw [maskProd88_eq]
      have hfu := count_le_field_true k b c ⟨h, hh30⟩ ⟨m, hm15⟩ hfeas i (mem_range.mp hi)
      rw [← div_eq_mul_inv] at *
      rw [← mul_div_right_comm]
      exact mul_le_mul_of_nonneg_right hfu (by positivity)
  · -- Case c ≥ sweepFromCount b.val: both sides are 0!
    have hzero : ∀ h : Fin 30, matrix (splitBlock p e B) up c h = 0 := by
      intro h
      rw [matrix_entry B p e hpe up c h, capped_arrivals]
      refine sum_eq_zero fun m _ => ?_
      have hnf : ¬ feasible b c h m := by
        intro hf
        have := hf.1
        fin_cases b <;> dsimp [sweepFromCount] at hc <;> omega
      simp [hnf]
    have hact0 : act (matrix (splitBlock p e B) up) w c = 0 := by
      unfold act
      exact sum_eq_zero fun h _ => by rw [hzero h, zero_mul]
    rw [hout, if_neg hc]
    cases up <;> simp [hact0]

private theorem arrSafe_sound {v : Array ℕ} (h : arrSafe v = true) :
    ∀ c < 30, v.getD c 0 ≤ 2^700 := by
  intro c hc
  exact of_decide_eq_true (List.all_eq_true.mp h c (List.mem_range.mpr hc))

/-- Soundness of the full 11-block `dpRunSafe` against `SweepMatrix.value`. -/
theorem dpRunSafe_sound (k : Fin 3) (sp : SweepParams)
    (hP : ∀ b : Fin 11, sp.pAt b < 2048) (p e : ℕ) (hpe : p ≤ e) (up : Bool)
    (hsafe : (dpRunSafe k sp (if up then e else p) up).1 = true) (c : Fin 30) :
    let g : Fin 30 → ℚ := fun x =>
      if x.val < 13 then FirstCover.UnionLaw.guardPrice FirstCover.UnionLaw.guardCounts x.val sp.guard else 0
    let bs : List (Block (Fin 30)) := List.ofFn fun b : Fin 11 =>
      SweepMatrix.byArrivals k b (sweepEntry k b (sp.pAt b) (sp.rhoAt b))
        (sweepEntry_nonneg k b (sp.pAt b) (sp.rhoAt b))
    let ls := bs.map (splitBlock p e)
    let out := (dpRunSafe k sp (if up then e else p) up).2
    if up then
      value true g ls c ≤ (out.getD c.val 0 : ℚ) / 2^200
    else
      (out.getD c.val 0 : ℚ) / 2^200 ≤ value false g ls c := by
  intro g bs ls out
  -- Unpack the 11 safety flags from `hsafe`
  dsimp only [dpRunSafe] at hsafe
  simp only [Bool.and_eq_true] at hsafe
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hs11, hs10⟩, hs9⟩, hs8⟩, hs7⟩, hs6⟩, hs5⟩, hs4⟩, hs3⟩, hs2⟩, hs1⟩, _⟩ := hsafe
  have h11 : ∀ x : Fin 30, if up then g x ≤ ((dpTerm sp.guard up).getD x.val 0 : ℚ) / 2^200
      else ((dpTerm sp.guard up).getD x.val 0 : ℚ) / 2^200 ≤ g x :=
    fun x => (dpTerm_sound sp.guard up x).1
  have hstep := fun (b : Fin 11) (v : Array ℕ) (hv : arrSafe v = true) (w : Fin 30 → ℚ)
      (hw : ∀ x : Fin 30, if up then w x ≤ (v.getD x.val 0 : ℚ) / 2^200
                          else (v.getD x.val 0 : ℚ) / 2^200 ≤ w x) (x : Fin 30) =>
    dpLayer_sound k b (sp.pAt b) (hP b) (sp.rhoAt b) p e hpe up v (arrSafe_sound hv) w hw x
  have h10 := hstep 10 _ hs11 _ h11
  have h9  := hstep 9  _ hs10 _ h10
  have h8  := hstep 8  _ hs9  _ h9
  have h7  := hstep 7  _ hs8  _ h8
  have h6  := hstep 6  _ hs7  _ h7
  have h5  := hstep 5  _ hs6  _ h6
  have h4  := hstep 4  _ hs5  _ h5
  have h3  := hstep 3  _ hs4  _ h4
  have h2  := hstep 2  _ hs3  _ h3
  have h1  := hstep 1  _ hs2  _ h2
  have h0  := hstep 0  _ hs1  _ h1
  have hls : ls =
      [splitBlock p e (byArrivals k 0 (sweepEntry k 0 (sp.pAt 0) (sp.rhoAt 0)) (sweepEntry_nonneg k 0 _ _)),
       splitBlock p e (byArrivals k 1 (sweepEntry k 1 (sp.pAt 1) (sp.rhoAt 1)) (sweepEntry_nonneg k 1 _ _)),
       splitBlock p e (byArrivals k 2 (sweepEntry k 2 (sp.pAt 2) (sp.rhoAt 2)) (sweepEntry_nonneg k 2 _ _)),
       splitBlock p e (byArrivals k 3 (sweepEntry k 3 (sp.pAt 3) (sp.rhoAt 3)) (sweepEntry_nonneg k 3 _ _)),
       splitBlock p e (byArrivals k 4 (sweepEntry k 4 (sp.pAt 4) (sp.rhoAt 4)) (sweepEntry_nonneg k 4 _ _)),
       splitBlock p e (byArrivals k 5 (sweepEntry k 5 (sp.pAt 5) (sp.rhoAt 5)) (sweepEntry_nonneg k 5 _ _)),
       splitBlock p e (byArrivals k 6 (sweepEntry k 6 (sp.pAt 6) (sp.rhoAt 6)) (sweepEntry_nonneg k 6 _ _)),
       splitBlock p e (byArrivals k 7 (sweepEntry k 7 (sp.pAt 7) (sp.rhoAt 7)) (sweepEntry_nonneg k 7 _ _)),
       splitBlock p e (byArrivals k 8 (sweepEntry k 8 (sp.pAt 8) (sp.rhoAt 8)) (sweepEntry_nonneg k 8 _ _)),
       splitBlock p e (byArrivals k 9 (sweepEntry k 9 (sp.pAt 9) (sp.rhoAt 9)) (sweepEntry_nonneg k 9 _ _)),
       splitBlock p e (byArrivals k 10 (sweepEntry k 10 (sp.pAt 10) (sp.rhoAt 10)) (sweepEntry_nonneg k 10 _ _))] := by
    simp [ls, bs, List.ofFn_succ, Fin.succ]
  rw [hls]
  cases up <;> simpa only [value, out, dpRunSafe] using h0 c

/-- Soundness of `checkBracket` against `∑ c, startMass k q c * walk p e ... c`. -/
theorem checkBracket_sound (k : Fin 3) (q p e : ℕ) (hpe : p ≤ e) (sp : SweepParams)
    (hok : (checkBracket k q p e sp).1 = true) :
    let g : Fin 30 → ℚ := fun x =>
      if x.val < 13 then FirstCover.UnionLaw.guardPrice FirstCover.UnionLaw.guardCounts x.val sp.guard else 0
    let bs : List (Block (Fin 30)) := List.ofFn fun b : Fin 11 =>
      SweepMatrix.byArrivals k b (sweepEntry k b (sp.pAt b) (sp.rhoAt b))
        (sweepEntry_nonneg k b (sp.pAt b) (sp.rhoAt b))
    (∑ c : Fin 30, startMass k q c * walk p e g bs (decide (e = 1)) c) ≤
      (((checkBracket k q p e sp).2 : ℕ) : ℚ) / ((2^200 * (16 * 2^k.val)^q : ℕ) : ℚ) := by
  intro g bs
  unfold checkBracket at hok ⊢
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨⟨hokP, hst⟩, hsb⟩, hokV⟩ := hok
  have hP : ∀ b : Fin 11, sp.pAt b < 2048 := fun b =>
    of_decide_eq_true (List.all_eq_true.mp hokP b.val (List.mem_range.mpr b.isLt))
  have hvt := fun c : Fin 30 => dpRunSafe_sound k sp hP p e hpe true hst c
  simp only [↓reduceIte] at hvt
  have hwalk : ∀ c : Fin 30,
      walk p e g bs (decide (e = 1)) c ≤
        ((((dpRunSafe k sp e true).2.getD c.val 0 -
          (if e = 1 then Array.replicate 30 0 else (dpRunSafe k sp p false).2).getD c.val 0 : ℕ) : ℚ) /
          (2^200 : ℚ)) := by
    intro c
    rw [walk_eq]
    have hvle : (if e = 1 then Array.replicate 30 0 else (dpRunSafe k sp p false).2).getD c.val 0 ≤
        (dpRunSafe k sp e true).2.getD c.val 0 :=
      of_decide_eq_true (List.all_eq_true.mp hokV c.val (List.mem_range.mpr c.isLt))
    by_cases he1 : e = 1
    · simp only [he1, decide_true, ↓reduceIte, Array.getD, Array.size_replicate, c.isLt,
        Array.getElem_replicate, Nat.sub_zero]
      exact hvt c
    · simp only [he1, decide_false, Bool.false_eq_true, ↓reduceIte] at hsb hvle ⊢
      have hvb := dpRunSafe_sound k sp hP p e hpe false hsb c
      simp only [Bool.false_eq_true, ↓reduceIte] at hvb
      rw [crossed_eq, Nat.cast_sub hvle, sub_div]
      exact sub_le_sub (hvt c) hvb
  -- Contract with `startMass k q c`
  have hsum : (∑ c : Fin 30, startMass k q c * walk p e g bs (decide (e = 1)) c) ≤
      ∑ c : Fin 30, startMass k q c *
        ((((dpRunSafe k sp e true).2.getD c.val 0 -
          (if e = 1 then Array.replicate 30 0 else (dpRunSafe k sp p false).2).getD c.val 0 : ℕ) : ℚ) /
          (2^200 : ℚ)) :=
    sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hwalk c) (startMass_nonneg k q c)
  refine hsum.trans (le_of_eq ?_)
  dsimp only [contractDiff]
  rw [foldl_add_range, zero_add, ← Fin.sum_univ_eq_sum_range]
  push_cast
  rw [sum_div]
  refine sum_congr rfl fun c _ => ?_
  unfold startMass
  rw [fastEq]
  push_cast
  ring

/-- Helper: map endpoint `e ∈ {1,2,3,5,8,13,20,29}` to index `0..7`. -/
def endpointIdx (e : ℕ) : ℕ :=
  match e with
  | 1 => 0 | 2 => 1 | 3 => 2 | 5 => 3
  | 8 => 4 | 13 => 5 | 20 => 6 | _ => 7

def paramsOf (sps : List SweepParams) (e : ℕ) : SweepParams :=
  sps.getD (endpointIdx e) ⟨[], [], 0⟩

/-- Soundness of `checkRowBrackets` summed over all 8 endpoints `MiddleBand.endpoints true false`. -/
theorem checkRowBrackets_sound (k : Fin 3) (q : ℕ) (sps : List SweepParams)
    (hok : (checkRowBrackets k q sps).1 = true) :
    let s := sweepSchedule k (paramsOf sps)
    (∑ e ∈ MiddleBand.endpoints true false,
      ∑ c : Fin 30, startMass k q c * walk (pred8 e) e (s.terminal e) (s.blocks e) (decide (e = 1)) c) ≤
      (((checkRowBrackets k q sps).2 : ℕ) : ℚ) / ((2^200 * (16 * 2^k.val)^q : ℕ) : ℚ) := by
  intro s
  have hend : MiddleBand.endpoints true false = {1, 2, 3, 5, 8, 13, 20, 29} := by decide +kernel
  have hpred : pred8 1 = 0 ∧ pred8 2 = 1 ∧ pred8 3 = 2 ∧ pred8 5 = 3 ∧
      pred8 8 = 5 ∧ pred8 13 = 8 ∧ pred8 20 = 13 ∧ pred8 29 = 20 := by decide +kernel
  unfold checkRowBrackets at hok ⊢
  simp only [List.range_succ, List.range_zero, List.foldl_append, List.foldl_cons, List.foldl_nil,
    oldEndpoints, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
    Bool.true_and, Bool.and_eq_true, zero_add] at hok ⊢
  obtain ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hok
  have b0 := checkBracket_sound k q 0 1 (by decide) (sps.getD 0 ⟨[], [], 0⟩) h0
  have b1 := checkBracket_sound k q 1 2 (by decide) (sps.getD 1 ⟨[], [], 0⟩) h1
  have b2 := checkBracket_sound k q 2 3 (by decide) (sps.getD 2 ⟨[], [], 0⟩) h2
  have b3 := checkBracket_sound k q 3 5 (by decide) (sps.getD 3 ⟨[], [], 0⟩) h3
  have b4 := checkBracket_sound k q 5 8 (by decide) (sps.getD 4 ⟨[], [], 0⟩) h4
  have b5 := checkBracket_sound k q 8 13 (by decide) (sps.getD 5 ⟨[], [], 0⟩) h5
  have b6 := checkBracket_sound k q 13 20 (by decide) (sps.getD 6 ⟨[], [], 0⟩) h6
  have b7 := checkBracket_sound k q 20 29 (by decide) (sps.getD 7 ⟨[], [], 0⟩) h7
  rw [hend]
  simp only [sum_insert, mem_insert, mem_singleton, OfNat.ofNat_ne_ofNat, or_self,
    not_false_eq_true, sum_singleton, hpred.1, hpred.2.1, hpred.2.2.1, hpred.2.2.2.1,
    hpred.2.2.2.2.1, hpred.2.2.2.2.2.1, hpred.2.2.2.2.2.2.1, hpred.2.2.2.2.2.2.2]
  push_cast
  simp only [add_div]
  have add8 : ∀ (a0 a1 a2 a3 a4 a5 a6 a7 c0 c1 c2 c3 c4 c5 c6 c7 : ℚ),
      a0 ≤ c0 → a1 ≤ c1 → a2 ≤ c2 → a3 ≤ c3 → a4 ≤ c4 → a5 ≤ c5 → a6 ≤ c6 → a7 ≤ c7 →
      a0 + (a1 + (a2 + (a3 + (a4 + (a5 + (a6 + a7)))))) ≤
      c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 := by intros; linarith
  exact add8 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ b0 b1 b2 b3 b4 b5 b6 b7

/-- Complete row reduction: given the physical `cap` for `sweepSchedule k (paramsOf sps)` and
a verified `checkRowBrackets` + weighted `sweepTicks` inequality, concludes `sweepRetained` at `(k, q)`. -/
theorem sweep_of_directed_check (k : Fin 3) (q : ℕ) (sps : List SweepParams)
    (hok : (checkRowBrackets k q sps).1 = true)
    (hwt : W k q * (MiddleBand.sweepCharge k q +
      (((checkRowBrackets k q sps).2 : ℕ) : ℚ) / ((2^200 * (16 * 2^k.val)^q : ℕ) : ℚ)) ≤
      (sweepTicks k q : ℚ))
    (cap : ∀ e ∈ MiddleBand.endpoints true false, ∀ h : History,
      accepts (pred8 e) e (decide (e = 1)) h.2 →
      prob q (fun a r =>
        (Event.regular k a r ∧ MiddleBand.atPeak k true false e a r) ∧ encode k a r = h) ≤
        startMass k q h.1 *
          productMass ((sweepSchedule k (paramsOf sps)).terminal e)
            ((sweepSchedule k (paramsOf sps)).block e) h.1 h.2) :
    W k q * (MiddleBand.sweepCharge k q + prob q (fun a r =>
      Event.regular k a r ∧ MiddleBand.sweepAllowed (MiddleBand.physical k q) a r)) ≤
      (sweepTicks k q : ℚ) := by
  let s := sweepSchedule k (paramsOf sps)
  refine le_trans ?_ hwt
  refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (W_nonneg k q)
  refine (MiddleBand.partition k true false (fun a r => Event.regular k a r) (q := q)).le.trans ?_
  refine (sum_le_sum fun e he => ?_).trans (checkRowBrackets_sound k q sps hok)
  rw [fiber_sum (encode k) (fun a r => Event.regular k a r ∧ MiddleBand.atPeak k true false e a r)]
  have hsum : (∑ h : History,
      startMass k q h.1 * traceMass (pred8 e) e (s.terminal e) (s.block e)
        (decide (e = 1)) h.1 h.2) =
      ∑ i, startMass k q i * walk (pred8 e) e (s.terminal e) (s.blocks e) (decide (e = 1)) i := by
    rw [Fintype.sum_prod_type]
    simp only [← mul_sum, trace_sum, Schedule.blocks]
  rw [← hsum]
  refine sum_le_sum fun h _ => ?_
  rw [trace_gate]
  split
  · exact cap e he h (by assumption)
  · rename_i bad
    have empty : ∀ a r, ¬ ((Event.regular k a r ∧ MiddleBand.atPeak k true false e a r) ∧
        encode k a r = h) := by
      rintro a r ⟨⟨_, pk⟩, rfl⟩
      have hbr : ∀ m, MiddleBand.bracket (MiddleBand.endpoints true false) m e ↔
          m ≤ e ∧ (e = 1 ∨ pred8 e < m) := by
        intro m
        have first : 1 ∈ MiddleBand.endpoints true false := by simp [MiddleBand.endpoints]
        have pos : ∀ f ∈ MiddleBand.endpoints true false, 1 ≤ f := by
          intro f hf; simp [MiddleBand.endpoints] at hf; omega
        constructor
        · rintro ⟨hle, least⟩
          refine ⟨hle, ?_⟩
          by_cases h1 : e = 1
          · exact Or.inl h1
          right
          have hm : 0 < m := by
            have := pos e he; by_contra! z; have := least 1 first (by omega); omega
          suffices pred8 e ≤ m - 1 by omega
          apply Finset.sup_le_iff.mpr
          intro f hf
          obtain ⟨mem, lt⟩ := Finset.mem_filter.mp hf
          change f ≤ m - 1
          by_contra! gt
          exact (not_le.mpr lt) (least f mem (by omega))
        · rintro ⟨hle, one | gt⟩
          · exact ⟨hle, fun f hf _ => one.le.trans (pos f hf)⟩
          refine ⟨hle, fun f hf mf => ?_⟩
          by_contra! lt
          have le : f ≤ pred8 e := Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨hf, lt⟩)
          omega
      have hacc : accepts (pred8 e) e (decide (e = 1)) (encode k a r).2 := by
        have pc : MiddleBand.sweepAllowed (MiddleBand.physical k q) a r ∧
            (∀ b, MiddleBand.adjusted k a r b (MiddleBand.survivors k a r b) ≤ e) ∧
            (e = 1 ∨ ∃ b, pred8 e < MiddleBand.adjusted k a r b (MiddleBand.survivors k a r b)) := by
          unfold MiddleBand.atPeak at pk
          rw [hbr, MiddleBand.peak_le, ← not_le, MiddleBand.peak_le, not_forall] at pk
          simpa only [not_le] using pk
        obtain ⟨allowed, hi, lo⟩ := pc
        obtain ⟨_, _, exactExit, late⟩ := encode_exact k a r allowed
        constructor
        · intro b
          by_cases hb : b.val < 9
          · exact (exactExit ⟨b.val, hb⟩).le.trans (hi _)
          · rw [late b (by omega)]; exact Nat.zero_le _
        · rcases lo with one | ⟨i, gt⟩
          · exact Or.inl (decide_eq_true one)
          · exact Or.inr ⟨⟨i.val, by omega⟩, gt.trans_le (exactExit i).symm.le⟩
      exact bad hacc
    simp [prob, avg, Masks.ind, empty]

end
#print axioms dpLayer_sound
#print axioms dpRunSafe_sound
#print axioms checkBracket_sound
#print axioms checkRowBrackets_sound
#print axioms sweep_of_directed_check
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.SweepDirected
