import Uniform2754LateSurvivalCost
/-!
Release patterns: the regions of one pattern are disjoint inside the pattern event
(danieljperry-c1, survival route, step 2b of `Uniform2754LateSurvivalKernelPlan.md`).

The census regions at a date only **cover** the first-failure buckets (`regionCover`); they do not
partition them.  What is true is laminar: a region's representative is `generated`, so lane `i`
has history `unused` (owner differs), `follow` (`frozen k (j+1) (b i)`) or `gone r`
(`frozen k r (b i)`), and for a fixed `r` the `frozen` classes partition the tickets.

The **pattern** of a record is its combinatorial data, per lane `unused`, `follow` or
`gone r d`.  `laneEv` is the event a pattern entry asserts about a lane's ticket and `patEv` the
product event.  Then:

* `history_patEv`: a record's history lies inside its pattern event.
* `region_eq`: two regions with the same pattern that share a bucket are equal.
* `pattern_mass`: `∑ H ∈ regions with pattern D, probability H ≤ probability (patEv D)`,
  with no overcount inside a pattern.
* `pattern_weight`: the same with the census weight, the cost being `costOf` of the pattern's
  release data.

So the chain can live on patterns, and regions enter only here, at the kill date.  Complete proof.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

namespace Alive

/-- What a pattern records about one lane. -/
inductive Lane where
  | unused
  | follow
  | gone (r : ℕ) (d : ℤ)
deriving DecidableEq

/-- A release pattern: one entry per lane. -/
abbrev Pat (n : ℕ) := Fin n → Lane

/-- The event a pattern entry asserts about a lane's ticket, at date `j` for ticket `x`. -/
def laneEv (k : Fin 3) (x : Ticket) (j : ℕ) : Lane → Ticket → Prop
  | .unused => fun y => Event.owner k y ≠ Event.owner k x
  | .follow => fun y => (Event.path k y).site (j + 1) = (Event.path k x).site (j + 1)
  | .gone r d => fun y =>
      (releaseFrame (Event.path k x) j r).atSite 0 ((Event.path k y).site r) d

/-- The pattern event: every lane satisfies its entry. -/
def patEv (k : Fin 3) (x : Ticket) (j : ℕ) (D : Pat n) : Bucket n → Prop :=
  history fun i => laneEv k x j (D i)

/-- The pattern of a record. -/
def patOf (v : Population k n j x) : Pat n := fun i =>
  if i ∈ v.R then .gone (v.r i) (v.d i) else if i ∈ v.C then .follow else .unused

variable (v : Population k n j x)

theorem notR_of_C {i : Fin n} (hi : i ∈ v.C) : i ∉ v.R := fun h =>
  disjoint_left.mp v.separate hi (mem_union_left _ h)

theorem notR_of_U {i : Fin n} (hi : i ∈ v.U) : i ∉ v.R := fun h =>
  disjoint_left.mp v.disjoint hi h

theorem notC_of_U {i : Fin n} (hi : i ∈ v.U) : i ∉ v.C := fun h =>
  disjoint_left.mp v.separate h (mem_union_right _ hi)

theorem patOf_R {i : Fin n} (hi : i ∈ v.R) : patOf v i = .gone (v.r i) (v.d i) := by
  unfold patOf; rw [if_pos hi]

theorem patOf_C {i : Fin n} (hi : i ∈ v.C) : patOf v i = .follow := by
  unfold patOf; rw [if_neg (notR_of_C v hi), if_pos hi]

theorem patOf_U {i : Fin n} (hi : i ∈ v.U) : patOf v i = .unused := by
  unfold patOf; rw [if_neg (notR_of_U v hi), if_neg (notC_of_U v hi)]

/-- Every lane is released, a companion, or unused. -/
theorem lane_cases (i : Fin n) : i ∈ v.R ∨ i ∈ v.C ∨ i ∈ v.U := by
  have h := v.all i
  simp only [mem_union] at h
  tauto

/-- A record's history lies inside its pattern event. -/
theorem history_patEv {b : Bucket n} (h : history v.H b) : patEv k x j (patOf v) b := by
  intro i
  rcases lane_cases v i with hi | hi | hi
  · rw [patOf_R v hi]
    exact v.site i hi (b i) (h i)
  · rw [patOf_C v hi]
    exact v.center i hi (b i) (h i)
  · rw [patOf_U v hi]
    have e := v.untouched i hi
    have hb := h i
    rw [e] at hb
    exact hb

/-! ### The lane histories of a generated record are `frozen` classes -/

theorem frozen_class {r : ℕ} {a b y : Ticket} (ha : frozen k r a y) (hb : frozen k r b y) :
    frozen k r a = frozen k r b := by
  funext z
  apply propext
  constructor
  · intro h
    exact ⟨fun t ht => (h.1 t ht).trans ((ha.1 t ht).symm.trans (hb.1 t ht)),
      fun t ht => (h.2.1 t ht).trans ((ha.2.1 t ht).symm.trans (hb.2.1 t ht)),
      h.2.2.trans (ha.2.2.symm.trans hb.2.2)⟩
  · intro h
    exact ⟨fun t ht => (h.1 t ht).trans ((hb.1 t ht).symm.trans (ha.1 t ht)),
      fun t ht => (h.2.1 t ht).trans ((hb.2.1 t ht).symm.trans (ha.2.1 t ht)),
      h.2.2.trans (hb.2.2.symm.trans ha.2.2)⟩

theorem gen_R {v : Population k n j x} {b : Bucket n} (g : generated v b) {i : Fin n}
    (hi : i ∈ v.R) : v.H i = frozen k (v.r i) (b i) := by
  obtain ⟨h, a, f, s, ok, stop, rfl⟩ := g
  have m : (s i).status = 2 := (mem_filter.mp hi).2
  show (s i).H = frozen k ((s i).stopAt) (b i)
  cases e : s i with
  | gone r d ok last => rfl
  | unused off clear => rw [e] at m; simp [Exit.status] at m
  | follow same => rw [e] at m; simp [Exit.status] at m

theorem gen_C {v : Population k n j x} {b : Bucket n} (g : generated v b) {i : Fin n}
    (hi : i ∈ v.C) : v.H i = frozen k (j + 1) (b i) := by
  obtain ⟨h, a, f, s, ok, stop, rfl⟩ := g
  have m : (s i).status = 1 := (mem_filter.mp hi).2
  show (s i).H = frozen k (j + 1) (b i)
  cases e : s i with
  | follow same => rfl
  | unused off clear => rw [e] at m; simp [Exit.status] at m
  | gone r d ok last => rw [e] at m; simp [Exit.status] at m

/-- Two generated records with the same pattern that share a bucket have the same history. -/
theorem gen_eq {v v' : Population k n j x} {b b' y : Bucket n}
    (g : generated v b) (g' : generated v' b') (same : patOf v = patOf v')
    (hy : history v.H y) (hy' : history v'.H y) : v.H = v'.H := by
  funext i
  have e := congrFun same i
  rcases lane_cases v i with hi | hi | hi
  · rw [patOf_R v hi] at e
    rcases lane_cases v' i with hi' | hi' | hi'
    · rw [patOf_R v' hi'] at e
      have er : v.r i = v'.r i := by injection e
      have a := hy i
      have a' := hy' i
      rw [gen_R g hi] at a ⊢
      rw [gen_R g' hi'] at a' ⊢
      rw [←er] at a' ⊢
      exact frozen_class a a'
    · rw [patOf_C v' hi'] at e; cases e
    · rw [patOf_U v' hi'] at e; cases e
  · rw [patOf_C v hi] at e
    rcases lane_cases v' i with hi' | hi' | hi'
    · rw [patOf_R v' hi'] at e; cases e
    · have a := hy i
      have a' := hy' i
      rw [gen_C g hi] at a ⊢
      rw [gen_C g' hi'] at a' ⊢
      exact frozen_class a a'
    · rw [patOf_U v' hi'] at e; cases e
  · rw [patOf_U v hi] at e
    rcases lane_cases v' i with hi' | hi' | hi'
    · rw [patOf_R v' hi'] at e; cases e
    · rw [patOf_C v' hi'] at e; cases e
    · rw [v.untouched i hi, v'.untouched i hi']

/-! ### Regions of one pattern -/

variable (k : Fin 3) (hn : 0 < n) (hj : j < 44)

/-- The pattern of a region: that of its representative. -/
def regionPat (x : Ticket) (H : Region n) : Pat n := patOf (representative k hn hj x H)

/-- Two regions with the same pattern that share a bucket are equal. -/
theorem region_eq (x : Ticket) {H H' : Region n} (m : H ∈ regions k hn hj x)
    (m' : H' ∈ regions k hn hj x) (same : regionPat k hn hj x H = regionPat k hn hj x H')
    {y : Bucket n} (hy : H y) (hy' : H' y) : H = H' := by
  have r := (represents k hn hj x m).1
  have r' := (represents k hn hj x m').1
  obtain ⟨b, _, g⟩ := builtFrom k hn hj x m
  obtain ⟨b', _, g'⟩ := builtFrom k hn hj x m'
  rw [←r] at hy
  rw [←r'] at hy'
  have e := gen_eq g g' same hy hy'
  rw [←r, ←r', e]

theorem region_patEv (x : Ticket) {H : Region n} (m : H ∈ regions k hn hj x)
    {y : Bucket n} (hy : H y) : patEv k x j (regionPat k hn hj x H) y := by
  have r := (represents k hn hj x m).1
  rw [←r] at hy
  exact history_patEv _ hy

/-- **No overcount inside a pattern.** -/
theorem pattern_mass (x : Ticket) (D : Pat n) :
    ∑ H ∈ (regions k hn hj x).filter (fun H => regionPat k hn hj x H = D), probability H ≤
      probability (patEv k x j D) := by
  unfold probability
  rw [←avgSum]
  apply avgMono
  intro y
  by_cases ex : ∃ H ∈ (regions k hn hj x).filter (fun H => regionPat k hn hj x H = D), H y
  · obtain ⟨H0, m0, h0⟩ := ex
    obtain ⟨mr, mp⟩ := mem_filter.mp m0
    have one : ∑ H ∈ (regions k hn hj x).filter (fun H => regionPat k hn hj x H = D),
        Masks.ind (H y) = Masks.ind (H0 y) := by
      apply sum_eq_single_of_mem H0 m0
      intro H mH ne
      obtain ⟨mr', mp'⟩ := mem_filter.mp mH
      unfold Masks.ind
      rw [if_neg]
      intro hy
      exact ne (region_eq k hn hj x mr' mr (mp'.trans mp.symm) hy h0)
    rw [one]
    have ev : patEv k x j D y := mp ▸ region_patEv k hn hj x mr h0
    unfold Masks.ind
    rw [if_pos h0, if_pos ev]
  · have zero : ∑ H ∈ (regions k hn hj x).filter (fun H => regionPat k hn hj x H = D),
        Masks.ind (H y) = 0 := by
      apply sum_eq_zero
      intro H mH
      unfold Masks.ind
      rw [if_neg]
      exact fun hy => ex ⟨H, mH, hy⟩
    rw [zero]
    unfold Masks.ind
    split <;> norm_num

/-- The release data a pattern carries. -/
def Pat.R (D : Pat n) : Finset (Fin n) := univ.filter fun i => ∃ r d, D i = .gone r d
def Pat.r (D : Pat n) (i : Fin n) : ℕ := match D i with | .gone r _ => r | _ => 0
def Pat.d (D : Pat n) (i : Fin n) : ℤ := match D i with | .gone _ d => d | _ => 0

/-- The census cost of a pattern. -/
def Pat.cost (D : Pat n) : ℚ := costOf D.R D.r D.d

theorem costOf_congr {R : Finset (Fin n)} {r r' : Fin n → ℕ} {d d' : Fin n → ℤ}
    (hr : ∀ i ∈ R, r i = r' i) (hd : ∀ i ∈ R, d i = d' i) : costOf R r d = costOf R r' d' := by
  have e1 : ∏ i ∈ R, (priorFee (d i) : ℚ) = ∏ i ∈ R, (priorFee (d' i) : ℚ) :=
    prod_congr rfl fun i hi => by rw [hd i hi]
  have e2 : (R.filter fun i => (d i).natAbs ≠ 1) = R.filter fun i => (d' i).natAbs ≠ 1 :=
    filter_congr fun i hi => by rw [hd i hi]
  have e3 : extraBlocks R r d = extraBlocks R r' d' := by
    unfold extraBlocks
    rw [e2]
    exact image_congr fun i hi => by
      have m : i ∈ R := (mem_filter.mp (mem_coe.mp hi)).1
      show (r i - 1) / 4 = (r' i - 1) / 4
      rw [hr i m]
  have e4 : blockFee R r d = blockFee R r' d' := by
    funext β
    unfold blockFee
    have p : (∃ i ∈ R, (d i).natAbs ≠ 1 ∧ (r i - 1) / 4 = β ∧ (d i).natAbs ≠ 2) ↔
        ∃ i ∈ R, (d' i).natAbs ≠ 1 ∧ (r' i - 1) / 4 = β ∧ (d' i).natAbs ≠ 2 := by
      constructor
      · rintro ⟨i, hi, h⟩
        rw [hd i hi, hr i hi] at h
        exact ⟨i, hi, h⟩
      · rintro ⟨i, hi, h⟩
        rw [←hd i hi, ←hr i hi] at h
        exact ⟨i, hi, h⟩
    simp only [p]
  unfold costOf
  rw [e1, e3, e4]

theorem costOf_nonneg (R : Finset (Fin n)) (r : Fin n → ℕ) (d : Fin n → ℤ) :
    0 ≤ costOf R r d := by
  unfold costOf
  apply div_nonneg (prod_nonneg fun i _ => by positivity)
  apply prod_nonneg
  intro β _
  unfold blockFee
  split <;> norm_num

theorem patOf_R_eq (v : Population k n j x) : (patOf v).R = v.R := by
  ext i
  simp only [Pat.R, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨r, d, e⟩
    rcases lane_cases v i with hi | hi | hi
    · exact hi
    · rw [patOf_C v hi] at e; cases e
    · rw [patOf_U v hi] at e; cases e
  · intro hi
    exact ⟨_, _, patOf_R v hi⟩

theorem patOf_cost (v : Population k n j x) : (patOf v).cost = costOf v.R v.r v.d := by
  unfold Pat.cost
  rw [patOf_R_eq]
  apply costOf_congr
  · intro i hi
    unfold Pat.r
    rw [patOf_R v hi]
  · intro i hi
    unfold Pat.d
    rw [patOf_R v hi]

/-- The census weight of the regions of one pattern. -/
theorem pattern_weight (x : Ticket) (D : Pat n) :
    ∑ H ∈ (regions k hn hj x).filter (fun H => regionPat k hn hj x H = D),
        regionWeight k hn hj x H ≤ probability (patEv k x j D) * D.cost := by
  have each : ∀ H ∈ (regions k hn hj x).filter (fun H => regionPat k hn hj x H = D),
      regionWeight k hn hj x H = probability H * D.cost := by
    intro H mH
    have mp := (mem_filter.mp mH).2
    rw [regionWeight_eq, ←patOf_cost]
    show probability H * (regionPat k hn hj x H).cost = _
    rw [mp]
  rw [sum_congr rfl each, ←sum_mul]
  exact mul_le_mul_of_nonneg_right (pattern_mass k hn hj x D) (costOf_nonneg _ _ _)

#print axioms region_eq
#print axioms pattern_mass
#print axioms pattern_weight

end Alive
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
