import Uniform2752S1bBoxesK0
import Uniform2752S1bBoxesK2
import Uniform2752RetainedConcrete

/-! Generalize `RetainedRankPacking`'s `selectBox`, `quote`, `sharedQuote`, `bracket`,
and `Clipped.price_bound` to arbitrary width `k : Fin 3` and load `q : ℕ` (`q ≤ 45`),
reusing `box0..box13` from `Uniform2752RetainedRankPacking` and adding the 6 block-1
boxes for `k = 0` and `k = 2`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Rank.Packed.S1b
open Finset SweepMatrix
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 1400
set_option Elab.async false

def selectBoxK (k : Fin 3) (z : Fin 11) (f : Option (Fin 4)) : LawBox :=
  if z.val = 1 then
    if k.val = 0 then
      match f with
      | none => boxK0_none
      | some _ => boxK0_3
    else if k.val = 1 then
      selectBox z f
    else
      match f with
      | none => boxK2_none
      | some i => if i.val = 1 then boxK2_1 else if i.val = 2 then boxK2_2 else boxK2_3
  else
    selectBox z f

theorem shapesK : ∀ k : Fin 3, ∀ z : Fin 11, ∀ f,
    (selectBoxK k z f).C = fromCount z ∧
    (selectBoxK k z f).H = toCount z ∧ fromCount z ≤ 34 ∧ toCount z ≤ 32 ∧
    (9 ≤ z.val → fromCount z ≤ 19) := by decide +kernel

def forcedBookK (k : Fin 3) (z : Fin 11) (i : Fin 4) : Option (Fin 4) :=
  if i ∈ Tariff.support k z then some i else none

def bookK (k : Fin 3) (z : Fin 11) : Part → Option (Fin 4)
  | .inl none => none
  | .inl (some i) => forcedBookK k z i
  | .inr _ => none

theorem bookK_ok (k : Fin 3) (z : Fin 11) (u : Part) :
    ∀ i, bookK k z u = some i → i ∈ Tariff.support k z := by
  rcases u with (_ | i) | _ <;> simp [bookK, forcedBookK]

theorem supportedBookK (k : Fin 3) (z : Fin 11) (f : Option (Fin 4))
    (ok : ∀ a, f = some a → a ∈ Tariff.support k z) :
    (selectBoxK k z f).Valid z (Tariff.support k z) f := by
  by_cases hz1 : z.val = 1
  · have hz : z = 1 := Fin.ext hz1
    subst hz
    fin_cases k
    · have hrep : representative 1 = 1 := by decide +kernel
      have hs : Tariff.support 0 1 = supportK0 := by decide +kernel
      change (selectBoxK 0 1 f).Valid 1 (Tariff.support 0 1) f
      rw [hs]
      cases f with
      | none => exact boxK0_none_valid 1 hrep
      | some i =>
        fin_cases i
        · exact False.elim ((show (0 : Fin 4) ∉ Tariff.support 0 1 by decide +kernel) (ok _ rfl))
        · exact False.elim ((show (1 : Fin 4) ∉ Tariff.support 0 1 by decide +kernel) (ok _ rfl))
        · exact False.elim ((show (2 : Fin 4) ∉ Tariff.support 0 1 by decide +kernel) (ok _ rfl))
        · exact boxK0_3_valid 1 hrep
    · simpa [selectBoxK] using supportedBook 1 f ok
    · have hrep : representative 1 = 1 := by decide +kernel
      have hs : Tariff.support 2 1 = supportK2 := by decide +kernel
      change (selectBoxK 2 1 f).Valid 1 (Tariff.support 2 1) f
      rw [hs]
      cases f with
      | none => exact boxK2_none_valid 1 hrep
      | some i =>
        fin_cases i
        · exact False.elim ((show (0 : Fin 4) ∉ Tariff.support 2 1 by decide +kernel) (ok _ rfl))
        · exact boxK2_1_valid 1 hrep
        · exact boxK2_2_valid 1 hrep
        · exact boxK2_3_valid 1 hrep
  · have hsup : Tariff.support k z = Tariff.support 1 z := by
      fin_cases k <;> fin_cases z <;> first | exact (hz1 rfl).elim | decide +kernel
    rw [selectBoxK, if_neg hz1, hsup]
    exact supportedBook z f (by rwa [← hsup])

def effLimit (k : Fin 3) (z : Fin 11) (e : ℕ) : ℕ :=
  if k.val = 0 ∧ z.val = 0 then e + 2 else e

def exitLimitK (k : Fin 3) (z : Fin 11) (e : ℕ) : ℕ :=
  exitLimit z (effLimit k z e)

theorem localCap_eq_eff (k : Fin 3) (e : ℕ) (z : Fin 11) (i h : FirstState) (u : Fin 15) :
    localCap k e z i h u ↔ localCap 1 (effLimit k z e) z i h u := by
  unfold localCap effLimit
  split_ifs <;> omega

def initialWeightK (k : Fin 3) (q c : ℕ) : ℕ :=
  Nat.choose q c * (16 * 2 ^ k.val - 1) ^ (q - c)

theorem initial_totalK (k : Fin 3) (q : ℕ) (hiq : q ≤ 45) :
    ∑ c ∈ range 34, initialWeightK k q c ≤ 64 ^ 45 := by
  have h1 : ∑ c ∈ range 34, initialWeightK k q c ≤
      ∑ c ∈ range (q + 1), initialWeightK k q c := by
    by_cases hq : q < 34
    · have eq : ∑ c ∈ range 34, initialWeightK k q c =
          ∑ c ∈ range (q + 1), initialWeightK k q c := by
        symm
        refine sum_subset (range_mono (by omega)) fun i _ hi => ?_
        have : q < i := by
          simp only [mem_range] at hi
          omega
        simp [initialWeightK, Nat.choose_eq_zero_of_lt this]
      exact le_of_eq eq
    · exact sum_le_sum_of_subset (range_mono (by omega))
  have h2 : ∑ c ∈ range (q + 1), initialWeightK k q c = (16 * 2 ^ k.val) ^ q := by
    have hpos : 1 ≤ 16 * 2 ^ k.val := by
      have : 1 ≤ 2 ^ k.val := Nat.one_le_two_pow
      omega
    have := add_pow 1 (16 * 2 ^ k.val - 1) q
    rw [show 1 + (16 * 2 ^ k.val - 1) = 16 * 2 ^ k.val by omega] at this
    rw [this]
    refine sum_congr rfl fun i _ => ?_
    simp [initialWeightK, mul_comm]
  have h3 : (16 * 2 ^ k.val) ^ q ≤ 64 ^ 45 := by
    have hw : 16 * 2 ^ k.val ≤ 64 := by
      fin_cases k <;> decide
    exact (Nat.pow_le_pow_left hw q).trans (Nat.pow_le_pow_right (by decide) hiq)
  exact h1.trans (h2.le.trans h3)

theorem initial_digitK (X W : ℕ → ℕ) (hX : ∀ c < 34, X c ≤ growth 11)
    (hW : ∑ i ∈ range 34, W i ≤ 64 ^ 45) :
    digit1280 (series 34 (2 ^ 1280) X * reverseSeries 34 (2 ^ 1280) W) 33 =
      ∑ i ∈ range 34, X i * W i := by
  have safe : (∑ i ∈ range 34, X i) * ∑ i ∈ range 34, W i < 2 ^ 1280 := by
    exact lt_of_le_of_lt
      (Nat.mul_le_mul (range_bound _ _ _ _ le_rfl hX) hW)
      (by decide +kernel)
  have v := dot_sum ({0} : Finset ℕ) 34 (2 ^ 1280) (fun _ => X) (fun _ => W)
    (by decide) (by simpa using safe)
  rw [digit1280_eq]
  simpa only [sum_singleton] using v

/-- 8-bit arrival block price (`0..255`, supporting all loads `q ∈ 29..45` where `max_block = 159`). -/
def block8 (a : Raw) (z : ℕ) (g : Fin 4) : ℕ := Raw.read block8 as 8 (4 * z + g.val)

def tariff8 (a : Raw) := UnionLaw.Certified.tariff (block8 a) a.fee a.guard a.front

theorem block8_eq (a : Raw) (z : Fin 11) (f : Fin 8) :
    (tariff8 a).blockPrice z f = block8 a z.val (Tariff.group f) :=
  UnionLaw.Certified.block8_eq ..

def Valid8 (a : Raw) :=
  (∀ z : Fin 11, ∀ g, block8 a z.val g ≤ 255) ∧
  (∀ i : Fin 44, a.fee i.val ≤ 2 ^ 88) ∧
  ∑ i, a.front i ≤ 2 ^ 224

def slotsK (k : Fin 3) (a : Raw) (j : ℕ) (z : Fin 11) :=
  ((tariff8 a).rates k).slots (tariff8 a).initial j z

def pieceK (k : Fin 3) (a : Raw) (j : ℕ) (z : Fin 11) (up : Bool) (limit : ℕ)
    (special head : Bool) (f : Fin 8) (V : PackedState) (c : ℕ) (u : Part) (d : Bool) :=
  let o := selectBoxK k z (bookK k z u)
  let p := block8 a z.val (Tariff.group f)
  let P := revPack (a.price j z special head u d) 16
  if P = 0 then 0 else
    dot (layer o.T o.M o.d up (exitLimitK k z limit) p) (V (carry u) (flag f d)) c (toCount z) * P

def actionK (k : Fin 3) (a : Raw) (j : ℕ) (z : Fin 11) (up : Bool) (limit : ℕ)
    (special head : Bool) (f : Fin 8) (V : PackedState) (c : ℕ) :=
  seven fun u => pieceK k a j z up limit special head f V c u true +
    pieceK k a j z up limit special head f V c u false

def stepK (k : Fin 3) (a : Raw) (j : ℕ) (z : Fin 11) (up : Bool) (limit : ℕ)
    (special head : Bool) (V : PackedState) (f : Fin 8) :=
  output (actionK k a j z up limit special head f V) up (672 + extra special) (fromCount z)

def laneCostK (k : Fin 3) (a : Raw) (z : Fin 11) (limit : ℕ) (i : FirstState)
    (u : Part) (h : FirstState) (D : Miss) :=
  cost z (Tariff.support k z) ((tariff8 a).blockPrice z) i h
    (univ.filter (localCap k limit z i h)) (bookK k z u) D

def kernelAtK (k : Fin 3) (a : Raw) (z : Fin 11) (up : Bool) (limit : ℕ) (i : FirstState)
    (b : Arm) (h m : ℕ) :=
  let o := selectBoxK k z (bookK k z b.1)
  directedLane o.T o.M o.d up (exitLimitK k z limit) (block8 a z.val (Tariff.group i.2)) i.1.val h m

theorem lane_boundK (k : Fin 3) (a : Raw) (z : Fin 11) (v : Valid8 a) (up : Bool) (limit : ℕ)
    (i : FirstState) (hi' : i.1.val < fromCount z) (b : Arm) (h m : ℕ)
    (hh : h < toCount z) (hm : m < 16) :
    kernelAtK k a z up limit i b h m ≤ 2 ^ 322 ∧
      Directed up 320 (laneCostK k a z limit i b.1 (destination i b h) (decode m))
        (kernelAtK k a z up limit i b h m) := by
  have ok := bookK_ok k z b.1
  have box := supportedBookK k z _ ok
  obtain ⟨l, r, _, height, old⟩ := shapesK k z (bookK k z b.1)
  have heq : (destination i b h).1.val = h := rowIndex_val _ _ (by omega)
  have pr : (tariff8 a).blockPrice z i.2 ≤ 255 := by
    rw [block8_eq]
    exact v.1 z _
  have e := box.extract up (effLimit k z limit) ((tariff8 a).blockPrice z) i (destination i b h) m
    (by rw [l]; exact hi') (by rw [r, heq]; exact hh) hm pr
    (fun ge => Nat.lt_succ_iff.mp (hi'.trans_le (old ge))) ok
  dsimp only at e
  rw [heq, block8_eq] at e
  have hfilt : univ.filter (localCap k limit z i (destination i b h)) =
      univ.filter (localCap 1 (effLimit k z limit) z i (destination i b h)) := by
    ext u
    simp [localCap_eq_eff]
  refine ⟨e.1.le, ⟨by unfold laneCostK cost; positivity, ?_⟩⟩
  unfold laneCostK kernelAtK exitLimitK
  rw [hfilt]
  exact e.2

def accumulatedK (k : Fin 3) (a : Raw) (z : Fin 11) (up : Bool) (limit : ℕ) (i : FirstState)
    (V : PackedState) (b : Arm) (m : ℕ) :=
  ∑ h ∈ range (toCount z), kernelAtK k a z up limit i b h m * successor V i b h

theorem pieceK_eq (k : Fin 3) (a : Raw) (j : ℕ) (z : Fin 11) (up : Bool) (limit : ℕ)
    (special head : Bool) (i : FirstState) (V : PackedState) (u : Part) (d : Bool) :
    pieceK k a j z up limit special head i.2 V i.1.val u d =
      series 16 (2 ^ 1280) (accumulatedK k a z up limit i V (u, d)) *
        reverseSeries 16 (2 ^ 1280) (a.price j z special head u d) := by
  unfold pieceK
  dsimp only
  rw [revPack_eq]
  split
  · next zero => rw [zero, mul_zero]
  · have eq (T : ℕ → ℕ) (M b' k' p : ℕ) :
        dot (layer T M b' up (exitLimitK k z limit) p) (V (carry u) (flag i.2 d)) i.1.val (toCount z) =
          series 16 (2 ^ 1280) fun m => ∑ h ∈ range (toCount z),
            directedLane T M b' up (exitLimitK k z limit) p i.1.val h m *
              successor V i (u, d) h := by
      have h' : layer T M b' up (exitLimitK k z limit) p =
          fun c h => series 16 (2 ^ 1280) (directedLane T M b' up (exitLimitK k z limit) p c h) := by
        funext c h
        exact layer_eq T M b' up (exitLimitK k z limit) p c h
      rw [h', dot_eq]
      rfl
    rw [eq]
    rfl

theorem actionK_eq (k : Fin 3) (a : Raw) (j : ℕ) (z : Fin 11) (up : Bool) (limit : ℕ)
    (special head : Bool) (i : FirstState) (V : PackedState) :
    actionK k a j z up limit special head i.2 V i.1.val =
      ∑ b : Arm, series 16 (2 ^ 1280) (accumulatedK k a z up limit i V b) *
        reverseSeries 16 (2 ^ 1280) (a.price j z special head b.1 b.2) := by
  unfold actionK
  rw [seven_eq, Fintype.sum_prod_type]
  refine sum_congr rfl fun u _ => ?_
  rw [Fintype.sum_bool]
  exact congrArg₂ (· + ·) (pieceK_eq k a j z up limit special head i V u true)
    (pieceK_eq k a j z up limit special head i V u false)

def armActionK (k : Fin 3) (a : Raw) (j : ℕ) (z : Fin 11) (limit : ℕ) (special head : Bool)
    (i : FirstState) (r : StatePrice) :=
  ∑ b : Arm, ∑ m ∈ range 16,
    (∑ h ∈ range (toCount z), laneCostK k a z limit i b.1 (destination i b h) (decode m) *
      r (carry b.1) (destination i b h)) *
    ((a.price j z special head b.1 b.2 m : ℚ) / 2 ^ (352 + extra special))

theorem stepK_bounds (k : Fin 3) (a : Raw) (j : ℕ) (z : Fin 11) (v : Valid8 a) (hj : j ≤ 35)
    (up : Bool) (limit : ℕ) (special head : Bool) (t : ℕ) (ht : t ≤ 10)
    (V : PackedState) (r : StatePrice) (tr : Tracks up t (toCount z) V r)
    (f : Fin 8) (c : ℕ) (hc : c < fromCount z) :
    let y := digit1280 (stepK k a j z up limit special head V f) c
    y ≤ growth (t + 1) ∧ Directed up 200 (armActionK k a j z limit special head (rowIndex c f) r) y := by
  obtain ⟨_, _, fromH, toH, _⟩ := shapesK k z none
  let F := actionK k a j z up limit special head f V
  have act (n : ℕ) (hn : n < fromCount z) :
      digit1280 (F n) 15 ≤ growth (t + 1) * 2 ^ (672 + extra special) ∧
      Directed up (200 + (672 + extra special))
        (armActionK k a j z limit special head (rowIndex n f) r) (digit1280 (F n) 15) := by
    let i := rowIndex n f
    have ix : i.1.val = n := rowIndex_val _ _ (hn.trans_le fromH)
    have eq := actionK_eq k a j z up limit special head i V
    rw [ix] at eq
    change F n = _ at eq
    rw [eq]
    refine action_bounds univ (toCount z) up (extra special) t
      (by unfold extra; split <;> omega) ht (by decide +kernel) toH
      (kernelAtK k a z up limit i) (successor V i)
      (fun b => a.price j z special head b.1 b.2)
      (fun b h m => laneCostK k a z limit i b.1 (destination i b h) (decode m))
      (fun b h => r (carry b.1) (destination i b h))
      (fun b m => (a.price j z special head b.1 b.2 m : ℚ) / 2 ^ (352 + extra special))
      (fun b _ h hh m hm => lane_boundK k a z v up limit i (by rwa [ix]) b h m hh hm)
      (fun b _ h hh => tr _ _ h hh) ?_
    intro b _ m _
    refine ⟨?_, Directed.exact_value ..⟩
    unfold Raw.price
    split
    · exact v.charge j z hj _ _ _ _
    · exact Nat.zero_le _
  intro y
  have small (n : ℕ) (hn : n < fromCount z) := rounded_bound up _ _ _ (act n hn).1
  have lim : growth (t + 1) < 2 ^ 1280 :=
    Nat.pow_lt_pow_right (by decide) (by omega)
  have eq : y = rounded up (672 + extra special) (digit1280 (F c) 15) := by
    unfold y stepK
    rw [digit1280_eq, output_eq]
    exact extract_series _ _ _ (fun n hn => (small n hn).trans_lt lim) _ hc
  rw [eq]
  exact ⟨small c hc, (act c hc).2.round⟩

def rowPayK (k : Fin 3) (a : Raw) (j : ℕ) (z : Fin 11) (limit : ℕ) (special head : Bool)
    (i h : FirstState) (r : StatePrice) (u : Part) (D : Miss) :=
  if Slots.pass j z D i h then
    laneCostK k a z limit i u h D * r (carry u) h * a.paid j z special head u D else 0

theorem flag_sumK (k : Fin 3) (a : Raw) (j : ℕ) (z : Fin 11) (limit : ℕ) (special head : Bool)
    (i : FirstState) (r : StatePrice) (u : Part) (m h : ℕ) :
    (∑ d : Bool, laneCostK k a z limit i u (destination i (u, d) h) (decode m) *
      r (carry u) (destination i (u, d) h) *
      ((a.price j z special head u d m : ℚ) / 2 ^ (352 + extra special))) =
    ∑ f : Fin 8, if Slots.pass j z (decode m) i (rowIndex h f) then
      laneCostK k a z limit i u (rowIndex h f) (decode m) *
        r (carry u) (rowIndex h f) * a.paid j z special head u (decode m) else 0 := by
  let D := decode m
  have hit_eq (d : Bool) : (hit j z D = d) ↔ (destination i (u, d) h).2 = flag i.2 (hit j z D) := by
    simp [destination, rowIndex, flag]
    cases d <;> cases hit j z D <;> decide
  by_cases ok : ∀ x : Fin 4, Front.slot z x = j → x ∈ D
  · rw [sum_eq_single_of_mem (flag i.2 (hit j z D)) (mem_univ _)]
    · rw [if_pos ((pass_iff j z D i _).mpr ⟨ok, rfl⟩)]
      rw [sum_eq_single_of_mem (hit j z D) (mem_univ _)]
      · unfold Raw.price Raw.paid
        rw [if_pos ⟨ok, rfl⟩]
        rfl
      · intro d _ hd
        unfold Raw.price
        rw [if_neg (fun h' => hd h'.2.symm)]
        simp
    · intro f _ hf
      rw [if_neg fun p => hf ((pass_iff j z D i _).mp p).2]
  · rw [sum_eq_zero, sum_eq_zero]
    · intro f _
      rw [if_neg fun p => ok ((pass_iff j z D i _).mp p).1]
    · intro d _
      unfold Raw.price
      rw [if_neg fun h' => ok h'.1]
      simp

theorem armActionK_eq (k : Fin 3) (a : Raw) (j : ℕ) (z : Fin 11) (limit : ℕ) (special head : Bool)
    (i : FirstState) (r : StatePrice) :
    armActionK k a j z limit special head i r =
      ∑ h : FirstState, if h.1.val < toCount z then
        ∑ u : Part, ∑ D : Miss, rowPayK k a j z limit special head i h r u D else 0 := by
  obtain ⟨_, _, _, toH, _⟩ := shapesK k z none
  unfold armActionK
  simp_rw [Fintype.sum_prod_type, sum_mul]
  rw [sum_comm]
  simp_rw [sum_comm (s := univ (α := Bool))]
  trans ∑ u : Part, ∑ m ∈ range 16, ∑ h ∈ range (toCount z),
      ∑ f : Fin 8, rowPayK k a j z limit special head i (rowIndex h f) r u (decode m)
  · refine sum_congr rfl fun u _ => sum_congr rfl fun m _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun h _ => flag_sumK k a j z limit special head i r u m h
  rw [sum_comm]
  simp_rw [sum_comm (s := range 16)]
  rw [sum_comm]
  simp_rw [← masks_sum]
  rw [sum_comm]
  simp_rw [sum_comm (s := univ (α := Fin 8))]
  rw [← trim (fun h => ∑ u : Part, ∑ D : Miss, rowPayK k a j z limit special head i h r u D)]
  · refine sum_congr rfl fun h _ => sum_congr rfl fun f _ => ?_
    exact sum_comm
  exact toH

def baseCostK (k : Fin 3) (a : Raw) (j : ℕ) (z : Fin 11) (limit : ℕ) (i h : FirstState) (D : Miss) :=
  laneCostK k a z limit i (.inr false) h D * (slotsK k a j z).weight D

def bonusK (k : Fin 3) (a : Raw) (j : ℕ) (z : Fin 11) (limit : ℕ) (i h : FirstState) (D : Miss) :=
  let s := slotsK k a j z
  laneCostK k a z limit i (.inl none) h D * s.freeWeight D +
    ∑ b ∈ Tariff.support k z, s.force b *
      (cost z (Tariff.support k z) ((tariff8 a).blockPrice z) i h
        (univ.filter (localCap k limit z i h)) (some b) D * s.weight D)

theorem sum_markK (k : Fin 3) (a : Raw) (j : ℕ) (z : Fin 11) (limit : ℕ) (head : Bool)
    (i h : FirstState) (r : StatePrice) (D : Miss) (ok : Slots.pass j z D i h) :
    (∑ u : Option (Fin 4), rowPayK k a j z limit true head i h r (.inl u) D) =
      bonusK k a j z limit i h D * r false h := by
  rw [Fintype.sum_option]
  unfold bonusK
  dsimp only
  rw [add_mul, sum_mul]
  apply congrArg₂ (· + · : ℚ → ℚ → ℚ)
  · simp only [rowPayK, if_pos ok, Raw.paid, Raw.charge, if_true, extra, carry]
    rw [show 352 + 231 = 583 by decide, a.changed_eq j z D]
    rfl
  · have eq : Tariff.support k z = univ.filter (· ∈ Tariff.support k z) := by
      simp
    conv_rhs => arg 1; rw [eq]
    rw [sum_filter]
    refine sum_congr rfl fun b _ => ?_
    by_cases hb : b ∈ Tariff.support k z
    · simp only [rowPayK, if_pos ok, Raw.paid, Raw.charge, if_pos hb, Option.isSome_some,
        Bool.and_self, if_true, extra, carry, laneCostK, bookK, forcedBookK]
      rw [show 352 + 231 = 583 by decide, a.force_paid j z D]
      change _ * ((tariff8 a).initial.force j (Front.slot z b) * _) * _ =
        (tariff8 a).initial.force j (Front.slot z b) * (_ * _) * _
      ring
    · simp [rowPayK, Raw.paid, Raw.charge, bookK, forcedBookK, hb]

theorem sum_rowsK (k : Fin 3) (a : Raw) (j : ℕ) (z : Fin 11) (limit : ℕ) (special head : Bool)
    (i h : FirstState) (r : StatePrice) (D : Miss) :
    (∑ u : Part, rowPayK k a j z limit special head i h r u D) =
      if Slots.pass j z D i h then
        a.combine special head r h (baseCostK k a j z limit i h D) (bonusK k a j z limit i h D)
      else 0 := by
  by_cases ok : Slots.pass j z D i h
  · rw [if_pos ok, Fintype.sum_sum_type, Fintype.sum_bool]
    cases special
    · have zero (u : Option (Fin 4)) :
          rowPayK k a j z limit false head i h r (.inl u) D = 0 := by
        cases u <;> simp [rowPayK, Raw.paid, Raw.charge]
      simp only [zero, sum_const_zero]
      simp only [rowPayK, if_pos ok, Raw.paid, Raw.charge, Bool.false_eq_true,
        if_false, extra, Nat.add_zero, carry, Raw.combine, baseCostK, Nat.cast_zero, zero_div,
        mul_zero, zero_mul, zero_add]
      rw [a.weight_eq j z D]
      rfl
    · rw [sum_markK k a j z limit head i h r D ok]
      have later : laneCostK k a z limit i (.inr true) h D =
          laneCostK k a z limit i (.inr false) h D := rfl
      cases head <;>
        simp only [rowPayK, if_pos ok, Raw.paid, Raw.charge, Bool.false_eq_true, if_false, if_true, extra,
          show 352 + 231 = 583 by decide, carry, Raw.combine, baseCostK, Nat.cast_zero, zero_div,
          mul_zero, zero_mul, later, a.later_paid j z D, a.normal_paid j z D] <;>
        exact (by ring)
  · simp [rowPayK, ok]

def capRowK (k : Fin 3) (z : Fin 11) (limit : ℕ) (T : Entry) (i h : FirstState) :=
  if h.1.val < toCount z then ∑ m ∈ univ.filter (localCap k limit z i h), T.pay i h m else 0

theorem exact_rowK (k : Fin 3) (a : Raw) (j : ℕ) (z : Fin 11) (limit : ℕ) (special head : Bool)
    (i h : FirstState) (r : StatePrice) :
    (if h.1.val < toCount z then
      ∑ u : Part, ∑ D : Miss, rowPayK k a j z limit special head i h r u D else 0) =
      a.combine special head r h
        (capRowK k z limit ((slotsK k a j z).ordinary j z) i h)
        (capRowK k z limit ((slotsK k a j z).modified j z) i h) := by
  unfold capRowK
  split
  · rw [sum_comm]
    simp_rw [sum_rowsK]
    have law : (slotsK k a j z).law = table z (Tariff.support k z) ((tariff8 a).blockPrice z) := rfl
    rw [plain _ _ _ _ _ law, modified _ _ _ _ _ law]
    cases special <;> cases head <;>
      simp only [Raw.combine, if_true, Bool.false_eq_true, if_false, add_zero, sum_mul, mul_sum,
        ← sum_add_distrib] <;>
      refine sum_congr rfl fun D _ => ?_
    all_goals by_cases hd : Slots.pass j z D i h <;>
      simp only [hd, if_true, if_false, baseCostK, bonusK, laneCostK, bookK, zero_mul, mul_zero,
        add_zero, add_mul, sum_mul]
  · simp [Raw.combine]

theorem exact_actionK (k : Fin 3) (a : Raw) (j : ℕ) (z : Fin 11) (limit : ℕ) (special head : Bool)
    (i : FirstState) (r : StatePrice) :
    let X := capRowK k z limit ((slotsK k a j z).ordinary j z)
    let Y := capRowK k z limit ((slotsK k a j z).modified j z)
    armActionK k a j z limit special head i r =
      if special then
        (∑ h, X i h * r true h) + (∑ h, Y i h * r false h) +
          if head then (tariff8 a).initial.normal * ∑ h, X i h * r false h else 0
      else ∑ h, X i h * r false h := by
  rw [armActionK_eq]
  simp_rw [exact_rowK]
  cases special <;> cases head <;>
    simp only [Raw.combine, if_true, Bool.false_eq_true, if_false,
      add_zero, sum_add_distrib, mul_sum]

def updateK (k : Fin 3) (a : Raw) (j : ℕ) (up : Bool) (limit : ℕ) (z : Fin 11)
    (V : PackedState) : PackedState :=
  let start := (j + 1) / 4
  fun b f =>
    if b then
      if start < z.val then stepK k a j z up limit true false V f else 0
    else
      if z.val = start then stepK k a j z up limit true true V f
      else stepK k a j z up limit false false V f

def gridUpdateK (k : Fin 3) (a : Raw) (j : ℕ) (up : Bool) (limit : ℕ) (z : Fin 11)
    (r : StatePrice) : StatePrice :=
  let start := (j + 1) / 4
  fun b i =>
    if b then
      if start < z.val then fine up (armActionK k a j z limit true false i r) else 0
    else
      if z.val = start then fine up (armActionK k a j z limit true true i r)
      else fine up (armActionK k a j z limit false false i r)

def backwardK (k : Fin 3) (a : Raw) (j : ℕ) (up : Bool) (limit : ℕ) : ℕ → PackedState
  | 0 => a.ending up
  | t + 1 => updateK k a j up limit (previous t) (backwardK k a j up limit t)

def gridBackK (k : Fin 3) (a : Raw) (j : ℕ) (up : Bool) (limit : ℕ) : ℕ → StatePrice
  | 0 => a.finalPrice up
  | t + 1 => gridUpdateK k a j up limit (previous t) (gridBackK k a j up limit t)

theorem tracksK (k : Fin 3) (a : Raw) (j : ℕ) (v : Valid8 a) (hj : j ≤ 35)
    (up : Bool) (limit t : ℕ) (ht : t ≤ 11) :
    Tracks up t (boundarySize t) (backwardK k a j up limit t) (gridBackK k a j up limit t) := by
  induction t with
  | zero => exact a.ending_tracks up
  | succ t ih =>
    have ht' : t ≤ 10 := by omega
    obtain ⟨left, right⟩ := previous_sizes t ht'
    have tr := ih (by omega)
    rw [← left] at tr
    intro b f h hh
    rw [← right] at hh
    have step' (s kd : Bool) :
        let y := digit1280 (stepK k a j (previous t) up limit s kd (backwardK k a j up limit t) f) h
        y ≤ growth (t + 1) ∧ Directed up 200
          (fine up (armActionK k a j (previous t) limit s kd (rowIndex h f)
            (gridBackK k a j up limit t))) y := by
      have e := stepK_bounds k a j (previous t) v hj up limit s kd t ht' _ _ tr f h hh
      exact ⟨e.1, e.2.grid⟩
    cases b
    · by_cases he : (previous t).val = (j + 1) / 4
      · simpa only [backwardK, gridBackK, updateK, gridUpdateK, Bool.false_eq_true, if_false, he,
          if_true] using step' true true
      · simpa only [backwardK, gridBackK, updateK, gridUpdateK, Bool.false_eq_true, if_false, he]
          using step' false false
    · by_cases he : (j + 1) / 4 < (previous t).val
      · simpa only [backwardK, gridBackK, updateK, gridUpdateK, if_true, he] using step' true false
      · simp only [backwardK, gridBackK, updateK, gridUpdateK, if_true, he, if_false,
          digit1280_eq, Nat.zero_div, Nat.zero_mod]
        exact ⟨Nat.zero_le _, Directed.zero ..⟩

def quoteK (k : Fin 3) (q : ℕ) (a : Raw) (j : ℕ) (up : Bool) (limit : ℕ) :=
  let V := backwardK k a j up limit 11 false 0
  digit1280 (series 34 (2 ^ 1280) (digit1280 V) * revPack (initialWeightK k q) 34) 33

theorem quoteK_eq (k : Fin 3) (q : ℕ) (hiq : q ≤ 45) (a : Raw) (j : ℕ)
    (v : Valid8 a) (hj : j ≤ 35) (up : Bool) (limit : ℕ) :
    let V := backwardK k a j up limit 11 false 0
    quoteK k q a j up limit = ∑ c ∈ range 34, digit1280 V c * initialWeightK k q c := by
  intro V
  have tr := tracksK k a j v hj up limit 11 le_rfl false 0
  unfold quoteK
  rw [revPack_eq]
  exact initial_digitK _ _ (fun c hc => (tr c hc).1) (initial_totalK k q hiq)

def representsK (k : Fin 3) (a : Raw) (j : ℕ) (up : Bool) (limit : ℕ)
    (B : Fin 11 → Marked FirstState) :=
  ∀ z, matrix (B z).plain up = capRowK k z limit ((slotsK k a j z).ordinary j z) ∧
    matrix (B z).special up = capRowK k z limit ((slotsK k a j z).modified j z)

theorem gridBackK_fold (k : Fin 3) (a : Raw) (j : ℕ) (hj : j ≤ 35) (up : Bool) (limit : ℕ)
    (B : Fin 11 → Marked FirstState) (ok : representsK k a j up limit B)
    (t : ℕ) (ht : t ≤ 11) :
    gridBackK k a j up limit t =
      folded up a.lastCost (tariff8 a).initial.normal (10 - (j + 1) / 4)
        ((List.ofFn B).drop (11 - t)) := by
  have len : (List.ofFn B).length = 11 := by simp
  induction t with
  | zero =>
    rw [gridBackK, Nat.sub_zero, List.drop_eq_nil_of_le (by omega), folded]
    rfl
  | succ t ih =>
    have lt : 11 - (t + 1) < (List.ofFn B).length := by omega
    have eq : (List.ofFn B)[11 - (t + 1)] = B (previous t) := by
      rw [List.getElem_ofFn]
      apply congrArg B
      ext
      simp only [previous, Nat.mod_eq_of_lt (show 10 - t < 11 by omega)]
      omega
    have size : ((List.ofFn B).drop (11 - t)).length = t := by rw [List.length_drop, len]; omega
    rw [gridBackK, ih (by omega), List.drop_eq_getElem_cons lt, eq,
      show 11 - (t + 1) + 1 = 11 - t by omega, folded]
    obtain ⟨x, y⟩ := ok (previous t)
    have ix : (previous t).val = 10 - t := Nat.mod_eq_of_lt (by omega)
    have head : (previous t).val = (j + 1) / 4 ↔ t = 10 - (j + 1) / 4 := by omega
    have late : (j + 1) / 4 < (previous t).val ↔ t < 10 - (j + 1) / 4 := by omega
    funext b i
    cases b <;> simp only [gridUpdateK, size, x, y, late, head, exact_actionK,
      Bool.false_eq_true, if_false, if_true, add_zero]

theorem gridBackK_prefix (k : Fin 3) (a : Raw) (j : ℕ) (hj : j ≤ 35) (up : Bool) (limit : ℕ)
    (B : Fin 11 → Marked FirstState) (ok : representsK k a j up limit B)
    (s : FirstRow j) (layers : List.ofFn B = pack s.pre s.head s.tail)
    (g : s.terminal = a.lastCost) (n : s.normal = (tariff8 a).initial.normal) :
    gridBackK k a j up limit 11 false =
      roundPrefix up s.terminal s.pre s.head s.tail s.normal s.normal_nonneg := by
  have e : 10 - (j + 1) / 4 = s.tail.length := by
    have := s.splitAt
    have := s.blocks
    omega
  rw [gridBackK_fold k a j hj up limit B ok _ le_rfl, Nat.sub_self, List.drop_zero, layers,
    e, ← g, ← n]
  exact funext fun i => prefix_fold ..

def averageK (k : Fin 3) (q : ℕ) (f : FirstState → ℚ) := ∑ i, firstMass k q i * f i

theorem width_pow_eq (k : Fin 3) (q : ℕ) :
    (((16 * 2 ^ k.val : ℕ) ^ q : ℕ) : ℚ) = (2 : ℚ) ^ ((4 + k.val) * q) := by
  have hw : 16 * 2 ^ k.val = 2 ^ (4 + k.val) := by
    fin_cases k <;> decide
  rw [hw, ← Nat.pow_mul]
  push_cast
  rfl

theorem averageK_eq (k : Fin 3) (q : ℕ) (f : FirstState → ℚ) :
    averageK k q f =
      ∑ c ∈ range 34, f (rowIndex c 0) * ((initialWeightK k q c : ℚ) / 2 ^ ((4 + k.val) * q)) := by
  rw [averageK, Fintype.sum_prod_type, ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun c _ => ?_
  rw [sum_eq_single_of_mem 0 (mem_univ _)]
  · have eq : rowIndex c.val 0 = (c, 0) := by simp [rowIndex, Nat.mod_eq_of_lt c.isLt]
    rw [eq, mul_comm, firstMass]
    simp only [if_true, width_pow_eq]
    rfl
  · intro u _ hu
    simp [firstMass, hu]

theorem quoteK_bound (k : Fin 3) (q : ℕ) (hiq : q ≤ 45) (a : Raw) (j : ℕ)
    (v : Valid8 a) (hj : j ≤ 35) (up : Bool) (limit : ℕ) :
    Directed up (200 + (4 + k.val) * q) (averageK k q (gridBackK k a j up limit 11 false))
      (quoteK k q a j up limit) := by
  rw [averageK_eq, quoteK_eq k q hiq a j v hj]
  exact Directed.sum _ _ _ fun c hc =>
    (tracksK k a j v hj up limit 11 le_rfl false 0 c (mem_range.mp hc)).2.mul
      (Directed.exact_value up ((4 + k.val) * q) (initialWeightK k q c))

theorem bracketK (k : Fin 3) (q : ℕ) (hiq : q ≤ 45) (a : Raw) (j : ℕ)
    (v : Valid8 a) (hj : j ≤ 35) (e p : ℕ)
    (B : Fin 11 → Marked FirstState) (upper : representsK k a j true e B)
    (lower : representsK k a j false p B)
    (s : FirstRow j) (layers : List.ofFn B = pack s.pre s.head s.tail)
    (g : s.terminal = a.lastCost) (n : s.normal = (tariff8 a).initial.normal)
    (delta : ℕ) (ok : quoteK k q a j true e ≤ delta + if e = 1 then 0 else quoteK k q a j false p) :
    s.directedCost k q e ≤ (delta : ℚ) / 2 ^ (200 + (4 + k.val) * q) := by
  have h := (quoteK_bound k q hiq a j v hj true e).2
  have l := (quoteK_bound k q hiq a j v hj false p).2
  rw [gridBackK_prefix k a j hj true e B upper s layers g n] at h
  rw [gridBackK_prefix k a j hj false p B lower s layers g n] at l
  simp only [if_true, Bool.false_eq_true, if_false] at h l
  unfold FirstRow.directedCost
  by_cases he : e = 1
  · simp only [if_pos he, sub_zero]
    simp only [if_pos he, add_zero] at ok
    exact h.trans (div_le_div_of_nonneg_right (by exact_mod_cast ok) (by positivity))
  · simp only [if_neg he, mul_sub, sum_sub_distrib]
    simp only [if_neg he] at ok
    have rate : (quoteK k q a j true e : ℚ) / 2 ^ (200 + (4 + k.val) * q) ≤
        (delta : ℚ) / 2 ^ (200 + (4 + k.val) * q) +
        (quoteK k q a j false p : ℚ) / 2 ^ (200 + (4 + k.val) * q) := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by exact_mod_cast ok) (by positivity)
    exact sub_le_iff_le_add.mpr (h.trans (rate.trans (add_le_add le_rfl l)))

/-! Fast `sharedQuoteK` matching `quoteK` for kernel `decide +kernel` checks. -/

def sharedPieceK (k : Fin 3) (a : Raw) (j : ℕ) (z : Fin 11) (up : Bool) (limit : ℕ)
    (special head : Bool) (f : Fin 8) (V : PackedState) (c : ℕ) (u : Part) (d : Bool) :=
  let P := revPack (a.price j z special head u d) 16
  if P = 0 then 0 else
    withGroup f fun g =>
      let o := selectBoxK k z (bookK k z u)
      quickDot (layer o.T o.M o.d up (exitLimitK k z limit) (block8 a z.val g))
        (V (carry u) (flag f d)) c (toCount z) * P

def sharedActionK (k : Fin 3) (a : Raw) (j : ℕ) (z : Fin 11) (up : Bool) (limit : ℕ)
    (special head : Bool) (f : Fin 8) (V : PackedState) (c : ℕ) :=
  seven fun u => sharedPieceK k a j z up limit special head f V c u true +
    sharedPieceK k a j z up limit special head f V c u false

def sharedStepK (k : Fin 3) (a : Raw) (j : ℕ) (z : Fin 11) (up : Bool) (limit : ℕ)
    (special head : Bool) (V : PackedState) (f : Fin 8) :=
  output (sharedActionK k a j z up limit special head f V) up (672 + extra special) (fromCount z)

def sharedUpdateK (k : Fin 3) (a : Raw) (j : ℕ) (up : Bool) (limit : ℕ) (z : Fin 11)
    (V : PackedState) : PackedState :=
  let start := (j + 1) / 4
  fun b f =>
    if b then
      if start < z.val then sharedStepK k a j z up limit true false V f else 0
    else
      if z.val = start then sharedStepK k a j z up limit true true V f
      else sharedStepK k a j z up limit false false V f

def sharedBackK (k : Fin 3) (a : Raw) (j : ℕ) (up : Bool) (limit : ℕ) : ℕ → PackedState
  | 0 => canonical (a.ending up)
  | t + 1 => canonical (sharedUpdateK k a j up limit (previous t) (sharedBackK k a j up limit t))

def sharedQuoteK (k : Fin 3) (q : ℕ) (a : Raw) (j : ℕ) (up : Bool) (limit : ℕ) :=
  let V := sharedBackK k a j up limit 11 false 0
  digit1280 (series 34 (2 ^ 1280) (digit1280 V) * revPack (initialWeightK k q) 34) 33

theorem sharedPieceK_eq (k : Fin 3) (a : Raw) (j : ℕ) (z : Fin 11) (up : Bool) (limit : ℕ)
    (special head : Bool) (f : Fin 8) (V : PackedState) (c : ℕ) (u : Part) (d : Bool) :
    sharedPieceK k a j z up limit special head f V c u d =
      pieceK k a j z up limit special head f V c u d := by
  simp only [sharedPieceK, pieceK, withGroup_eq, quickDot_eq]

theorem sharedActionK_eq (k : Fin 3) (a : Raw) (j : ℕ) (z : Fin 11) (up : Bool) (limit : ℕ)
    (special head : Bool) (f : Fin 8) (V : PackedState) :
    sharedActionK k a j z up limit special head f V =
      actionK k a j z up limit special head f V := by
  funext c
  simp only [sharedActionK, actionK, sharedPieceK_eq]

theorem sharedUpdateK_eq (k : Fin 3) (a : Raw) (j : ℕ) (z : Fin 11) (up : Bool) (limit : ℕ)
    (V : PackedState) :
    sharedUpdateK k a j up limit z V = updateK k a j up limit z V := by
  funext b f
  simp only [sharedUpdateK, updateK, sharedStepK, stepK, sharedActionK_eq]

theorem sharedBackK_eq (k : Fin 3) (a : Raw) (j : ℕ) (up : Bool) (limit t : ℕ) :
    sharedBackK k a j up limit t = backwardK k a j up limit t := by
  induction t with
  | zero => exact canonical_eq _
  | succ t ih => rw [sharedBackK, canonical_eq, sharedUpdateK_eq, ih, backwardK]

theorem sharedQuoteK_eq (k : Fin 3) (q : ℕ) (a : Raw) (j : ℕ) (up : Bool) (limit : ℕ) :
    sharedQuoteK k q a j up limit = quoteK k q a j up limit := by
  simp only [sharedQuoteK, quoteK, sharedBackK_eq]

/-! Bridge to `Retained.Clipped.row` for any `(k, q)`. -/

theorem matrixK_eq (k : Fin 3) (z : Fin 11) (x : Entry) (p e : ℕ) (hp : p ≤ e) (up : Bool) :
    matrix ((Retained.Clipped.clip z x).layer k z p e) up = capRowK k z (if up then e else p) x := by
  funext i h
  rw [← Entry.layer_sum, capRowK]
  by_cases fit : h.1.val < Retained.Clipped.limit z
  · have fit' : h.1.val < toCount z := fit
    rw [if_pos fit', sum_filter]
    refine sum_congr rfl fun m _ => ?_
    have mono : localCap k p z i h m → localCap k e z i h m :=
      fun ok hz => (ok hz).trans hp
    rw [Retained.Clipped.cut, if_pos fit]
    cases up
    · by_cases ok : localCap k p z i h m
      · simp [Entry.cut, ok, mono ok]
      · simp [Entry.cut, ok]
    · simp [Entry.cut]
  · have fit' : ¬ h.1.val < toCount z := fit
    simp [Retained.Clipped.cut, fit, fit']

def familyK (k : Fin 3) (a : Raw) (j p e : ℕ) (z : Fin 11) :=
  let A := Retained.Clipped.inputs (((tariff8 a).rates k).inputs (tariff8 a).initial j)
  (A.pieces k j p e z).block

theorem representsK_family (k : Fin 3) (a : Raw) (j p e : ℕ) (hp : p ≤ e) (up : Bool) :
    representsK k a j up (if up then e else p) (familyK k a j p e) := by
  intro z
  let r := (tariff8 a).rates k
  let v := (tariff8 a).initial
  constructor
  · exact matrixK_eq k z ((slotsK k a j z).ordinary j z) p e hp up
  · change matrix (((Retained.Clipped.inputs (r.inputs v j)).changeAt j z).layer k z p e) up = _
    rw [Retained.Clipped.change, matrixK_eq k z _ p e hp up]
    funext i h
    unfold capRowK
    split
    · exact sum_congr rfl fun m _ => r.retained v j z i h m
    · rfl

theorem price_boundK (k : Fin 3) (q : ℕ) (hiq : q ≤ 45) (a : Raw) (j e : ℕ) (hj : j < 36)
    (v : Valid8 a) (delta : ℕ)
    (ok : sharedQuoteK k q a j true e ≤ delta +
      if e = 1 then 0 else sharedQuoteK k q a j false (MiddleBand.past (fourth k q) e)) :
    (Retained.Clipped.row ((tariff8 a).rates k) (tariff8 a).initial k q e j hj).directedCost k q e ≤
      (delta : ℚ) / Retained.Compact.denom k q := by
  rw [sharedQuoteK_eq, sharedQuoteK_eq] at ok
  let p := MiddleBand.past (fourth k q) e
  have hp : p ≤ e := Finset.sup_le fun u hu => ((mem_filter.mp hu).2 : u < e).le
  let A := Retained.Clipped.inputs (((tariff8 a).rates k).inputs (tariff8 a).initial j)
  have hden : (Retained.Compact.denom k q : ℚ) = (2 : ℚ) ^ (200 + (4 + k.val) * q) := by
    unfold Retained.Compact.denom Contacts.Event.width
    rw [pow_add, mul_comm ((2 : ℚ) ^ 200)]
    have h1 := width_pow_eq k q
    push_cast at h1 ⊢
    rw [← h1]
  rw [hden]
  refine bracketK k q hiq a j v (by omega) e p (familyK k a j p e)
    (representsK_family k a j p e hp true) (representsK_family k a j p e hp false)
    (A.makeRow k j p e hj) ?_ rfl rfl delta ok
  exact A.packed k j p e hj

#print axioms price_boundK
#print axioms sharedQuoteK_eq
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Rank.Packed.S1b
