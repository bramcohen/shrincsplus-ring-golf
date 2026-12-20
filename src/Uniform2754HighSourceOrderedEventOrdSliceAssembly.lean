import Uniform2754HighSourceOrderedEventOrdSliceBridge4
import Uniform2754HighSourceOrderedEventOrdRunGas4
import Uniform2754HighSourceOrderedEventOrdFlagLe
import Uniform2754HighSourceOrderedEventOrdXiFour
import Uniform2754HighSourceOrderedEventOrdStepBounds
/-!
The one-date step assembled on the K = 0 route (danieljperry-c1).  Additive, new names.  No `sorry`.  No blanket Mathlib
import.  Imports OrdSliceBridge4 (the bridges, nxtRS), OrdRunGas4 (Z3_split_ge), OrdFlagLe (flag_le_mul_of_le), OrdXiFour
(xiW_four), OrdStepBounds (sliceStep_of_bounds).

Rational activities `act : ZMod 2049 -> Q` read on the chain, `u` rational.  Pure part:
* `O2B u act c`, `cutB u act c` : the exact cut-occupied term and the cut bound at `c`
  (`E` of the open line from `c` plus `act (c - 1)` times `O2B`); `Zcyc_le_cutB`.
* `cutB_le_cert` : `cutB <= (1 + act (c - 1) * th 0) * Pf f 2048 0` from the relative certificate conditions along the line
  and `f 2048 <= act (c - 1) * th 2049` at the cut (`Z3_le_rel`, `Z3b_cut_le`).
* `splitE`, `tot`, `splitE_le` : the split lower bound, the product of the `E` gases of segments separated by one site is
  at most `E` of the whole line (`Z3_split_ge` iterated).
Site level (`nxt = nxtRS`):
* `gasZ_le_optA` : OPTION A, `gasZ <= Xi * cutB` at any cut `c` (`flag_le_mul_of_le`, `pureZ_le_Zcyc_RS`).
* `gasZ_le_formB` : FORM (b), `gasZ <= cutB(c) + (Xi - 1) * (sum over k of forcedB_k)` on the window `{c1, c2, c3, c4}`:
  the pure gas over all slices at the far cut `c`, plus `Xi - 1` on the slices meeting the window, split by the first
  window site `x_k` occupied with `x_1 .. x_(k-1)` zeroed (`zeroAt`), each bounded at the cut `x_k` (`pureZat_le_RS_B`).
  (`Xi - 1`, not `Xi`: the no-occurrence part is already inside `cutB`.)
* `sliceStep_K0` : THE ASSEMBLED STEP.  `SliceStep` holds for `cur` and `nxtRS` once, for every admissible current slice,
  there are a far cut `c`, a lower cut `c0` and a segmentation `ms` with
  `min (optA) (formB) <= splitE (activities of the empty slice from c0) * Phi_s(S)`.
  This ratio hypothesis is the certificate; its proof is the finite check with the per-type `f, th` table through
  `cutB_le_cert` and `Z3b_cut_le` on the upper side and `splitE` on the lower side.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl

/-! ### The cut bound in its exact form, and the split lower bound (pure part) -/

/-- The exact cut-occupied term at the cut `c` for the rational activities `act` (read from `c` on). -/
def O2B (u : ℚ) (act : ZMod 2049 → ℚ) (c : ZMod 2049) : ℚ :=
  (Z3b u (fun k => act (c + (k : ZMod 2049))) (u, 1, 1) 2048 0).2.2

/-- The cut bound at `c`: `E` of the open line from `c` plus the activity of the cut site `c - 1` times `O2B`. -/
def cutB (u : ℚ) (act : ZMod 2049 → ℚ) (c : ZMod 2049) : ℚ :=
  (Z3 u (fun k => act (c + (k : ZMod 2049))) 2048 0).1 + act (c - 1) * O2B u act c

theorem Zcyc_le_cutB {u : ℚ} {act : ZMod 2049 → ℚ} (hu : 0 ≤ u) (hu1 : u ≤ 1) (hact : ∀ v, 0 ≤ act v)
    (c : ZMod 2049) : Zcyc u (fun k => act (c + (k : ZMod 2049))) 2048 ≤ cutB u act c := by
  have hA0 : ∀ i, 0 ≤ (fun k : ℕ => act (c + (k : ZMod 2049))) i := fun i => hact _
  unfold Zcyc cutB O2B
  rw [Finset.sum_add_distrib]
  have hE : ∑ g : Fin 2048 → Bool, cycWt u (fun k => act (c + (k : ZMod 2049))) 2048 (List.ofFn g) false =
      (Z3 u (fun k => act (c + (k : ZMod 2049))) 2048 0).1 := by
    have := Z3st_eq_sum u (fun k => act (c + (k : ZMod 2049))) 2048 0 St.E
    simp only [Z3st] at this
    rw [this]
    exact Finset.sum_congr rfl fun g _ => rfl
  have hT := Zcyc_true_le_B hu hu1 hA0 2048
  have hc : act (c + ((2048 : ℕ) : ZMod 2049)) = act (c - 1) := by rw [last_eq]
  simp only [hc] at hT
  rw [hE]
  exact add_le_add le_rfl hT

/-- The certificate bound on `cutB`: with `A j = act (c + j)`, the relative certificate conditions along the line and
`f 2048 <= act (c - 1) * th 2049` at the cut give `cutB <= (1 + act (c - 1) * th 0) * Pf f 2048 0`. -/
theorem cutB_le_cert {u : ℚ} {act : ZMod 2049 → ℚ} {f th : ℕ → ℚ} (hu : 0 ≤ u) (hu1 : u ≤ 1) (hact : ∀ v, 0 ≤ act v)
    (c : ZMod 2049) (hf : ∀ j, j ≤ 2048 → 1 ≤ f j) (hth : ∀ j, j ≤ 2049 → 1 ≤ th j)
    (hend : f 2048 ≤ act (c - 1) * th 2049)
    (hO : ∀ j : ℕ, j < 2048 → 1 + act (c + (j : ZMod 2049)) * th (j + 1) ≤ th j * f j)
    (hE : ∀ j : ℕ, j < 2048 → f (j + 1) + u * act (c + (j : ZMod 2049)) * act (c + ((j + 1 : ℕ) : ZMod 2049)) * th (j + 2) ≤
      f j * f (j + 1)) :
    cutB u act c ≤ (1 + act (c - 1) * th 0) * Pf f 2048 0 := by
  have hA0 : ∀ i, 0 ≤ (fun k : ℕ => act (c + (k : ZMod 2049))) i := fun i => hact _
  have hf' : ∀ j, 0 ≤ j → j ≤ 0 + 2048 → 1 ≤ f j := fun j _ hj => hf j (by omega)
  have hth' : ∀ j, 0 ≤ j → j ≤ 0 + 2048 + 1 → 1 ≤ th j := fun j _ hj => hth j (by omega)
  have hO' : ∀ j : ℕ, 0 ≤ j → j < 0 + 2048 → 1 + (fun k : ℕ => act (c + (k : ZMod 2049))) j * th (j + 1) ≤ th j * f j :=
    fun j _ hj => hO j (by omega)
  have hE' : ∀ j : ℕ, 0 ≤ j → j < 0 + 2048 → f (j + 1) + u * (fun k : ℕ => act (c + (k : ZMod 2049))) j *
      (fun k : ℕ => act (c + (k : ZMod 2049))) (j + 1) * th (j + 2) ≤ f j * f (j + 1) :=
    fun j _ hj => hE j (by omega)
  have hc : act (c + ((2048 : ℕ) : ZMod 2049)) = act (c - 1) := by rw [last_eq]
  have hend' : f (0 + 2048) ≤ (fun k : ℕ => act (c + (k : ZMod 2049))) (0 + 2048) * th (0 + 2048 + 1) := by
    show f 2048 ≤ act (c + ((2048 : ℕ) : ZMod 2049)) * th 2049
    rw [hc]
    exact hend
  have h1 := Z3_le_rel hu hA0 2048 0 hf' hth' hO' hE'
  have h2 := Z3b_cut_le hu hu1 hA0 2048 0 hf' hth' hend' hO' hE'
  have hP := (Pf_pos_rel 2048 0 fun j _ hj => hf j (by omega)).le
  have hc1 := hact (c - 1)
  have hth0 := hth 0 (by omega)
  unfold cutB O2B
  have h3 : act (c - 1) * (Z3b u (fun k => act (c + (k : ZMod 2049))) (u, 1, 1) 2048 0).2.2 ≤
      act (c - 1) * (th 0 * Pf f 2048 0) := mul_le_mul_of_nonneg_left h2 hc1
  nlinarith [h1.1, h3]

/-- The product of the `E` gases of consecutive segments, each followed by one separating site. -/
def splitE (u : ℚ) (a : ℕ → ℚ) : List ℕ → ℕ → ℚ
  | [], _ => 1
  | m :: ms, i => (Z3 u a m i).1 * splitE u a ms (i + m + 1)

/-- The total length covered by the segments `ms` with their separating sites. -/
def tot : List ℕ → ℕ
  | [] => 0
  | m :: ms => m + 1 + tot ms

/-- The split lower bound: the product of the segment gases is at most the `E` gas of the whole line
(`Z3_split_ge`, iterated). -/
theorem splitE_le {u : ℚ} {a : ℕ → ℚ} (hu : 0 ≤ u) (ha : ∀ i, 0 ≤ a i) :
    ∀ (ms : List ℕ) (i : ℕ), splitE u a ms i ≤ (Z3 u a (tot ms) i).1 := by
  intro ms
  induction ms with
  | nil => intro i; simp [splitE, tot, Z3]
  | cons m ms ih =>
    intro i
    simp only [splitE, tot]
    calc (Z3 u a m i).1 * splitE u a ms (i + m + 1) ≤ (Z3 u a m i).1 * (Z3 u a (tot ms) (i + m + 1)).1 :=
          mul_le_mul_of_nonneg_left (ih _) (Z3_nonneg hu ha m i).1
      _ ≤ _ := (Z3_split_ge hu ha (tot ms) m i).1

#print axioms Zcyc_le_cutB
#print axioms cutB_le_cert
#print axioms splitE_le

open Finset
open scoped Classical
noncomputable section

/-! ### The two upper bounds at Site level -/

theorem xiW_eq_flag (Xi : ℝ) (S : Finset Site) (ρ : Finset (ZMod 2049)) :
    xiW Xi S ρ = if ¬ Meet S ρ then 1 else Xi := by
  unfold xiW xiInd
  by_cases h : Meet S ρ <;> simp [h]

/-- The pure weight of a next slice: the summand of `pureZ`. -/
def pureWt (u : ℝ) (a : Site → ℝ) (nxt : RunStruct) (S' : Finset Site) : ℝ :=
  match nxt S' with
  | none => 0
  | some l => u ^ l.length * ∏ x ∈ S', a x

theorem pureWt_nonneg {u : ℝ} {a : Site → ℝ} (hu : 0 ≤ u) (ha : ∀ x, 0 ≤ a x) (nxt : RunStruct) (S' : Finset Site) :
    0 ≤ pureWt u a nxt S' := by
  unfold pureWt
  rcases h : nxt S' with _ | l <;> simp only
  · exact le_rfl
  · exact mul_nonneg (pow_nonneg hu _) (Finset.prod_nonneg fun x _ => ha x)

theorem pureZ_eq_sum (u : ℝ) (a : Site → ℝ) (nxt : RunStruct) :
    pureZ u a nxt = ∑ S' : Finset Site, pureWt u a nxt S' := rfl

theorem gasZ_eq_flag_sum (u Xi : ℝ) (a : Site → ℝ) (At : Finset (ZMod 2049)) (nxt : RunStruct) :
    gasZ u Xi a At nxt = ∑ S' : Finset Site, (if ¬ Meet S' At then (1 : ℝ) else Xi) * pureWt u a nxt S' := by
  unfold gasZ pureWt
  refine Finset.sum_congr rfl fun S' _ => ?_
  rcases h : nxt S' with _ | l <;> simp only
  · simp
  · unfold gasWt
    rw [xiW_eq_flag]
    ring

/-- OPTION A: the flagged gas is at most `Xi` times the pure gas, and the pure gas is at most the cut bound at any `c`. -/
theorem gasZ_le_optA {uQ : ℚ} {actQ : ZMod 2049 → ℚ} (hu : 0 ≤ uQ) (hu1 : uQ ≤ 1) (hact : ∀ v, 0 ≤ actQ v)
    {Xi : ℝ} (hXi : 1 ≤ Xi) (At : Finset (ZMod 2049)) (c : ZMod 2049) :
    gasZ (uQ : ℝ) Xi (fun x => (actQ (cc x) : ℝ)) At nxtRS ≤ Xi * ((cutB uQ actQ c : ℚ) : ℝ) := by
  rw [gasZ_eq_flag_sum]
  have hu' : (0 : ℝ) ≤ (uQ : ℝ) := by exact_mod_cast hu
  have ha' : ∀ x : Site, (0 : ℝ) ≤ ((actQ (cc x) : ℚ) : ℝ) := fun x => by exact_mod_cast hact _
  refine flag_le_mul_of_le Finset.univ (fun S' => ¬ Meet S' At) Xi hXi _
    (fun S' => pureWt_nonneg hu' ha' nxtRS S') _ ?_
  rw [← pureZ_eq_sum]
  refine (pureZ_le_Zcyc_RS hu hact c).trans ?_
  exact_mod_cast Zcyc_le_cutB hu hu1 hact c

/-- The activities with the chain values of `cs` zeroed. -/
def zeroAt (act : ZMod 2049 → ℚ) (cs : List (ZMod 2049)) : ZMod 2049 → ℚ :=
  fun v => if v ∈ cs then 0 else act v

theorem zeroAt_nonneg {act : ZMod 2049 → ℚ} (hact : ∀ v, 0 ≤ act v) (cs : List (ZMod 2049)) :
    ∀ v, 0 ≤ zeroAt act cs v := by
  intro v
  unfold zeroAt
  split_ifs
  · exact le_rfl
  · exact hact v

/-- The forced-site term at the chain value `c` with the values of `cs` zeroed, as `pureZat_le_RS_B` gives it. -/
def forcedB (u : ℚ) (act : ZMod 2049 → ℚ) (cs : List (ZMod 2049)) (c : ZMod 2049) : ℚ :=
  zeroAt act cs c * O2B u (zeroAt act cs) (c + 1)

/-- FORM (b): the cut bound at the far cut `c` plus `Xi - 1` times the four first-occupied terms, the cut at each `x_k`.
(`Xi - 1`, not `Xi`: the pure gas of ALL slices is bounded by `cutB`, and the flag adds `Xi - 1` on the slices meeting the
window, split by the first occupied window site, with the earlier window sites zeroed.) -/
def formB (u : ℚ) (Xi : ℝ) (act : ZMod 2049 → ℚ) (c1 c2 c3 c4 c : ZMod 2049) : ℝ :=
  ((cutB u act c : ℚ) : ℝ) + (Xi - 1) * (((forcedB u act [] c1 : ℚ) : ℝ) + ((forcedB u act [c1] c2 : ℚ) : ℝ) +
    ((forcedB u act [c1, c2] c3 : ℚ) : ℝ) + ((forcedB u act [c1, c2, c3] c4 : ℚ) : ℝ))

/-- A restricted pure sum, over slices containing `x0` and avoiding the sites with chain values in `cs`, is at most the
`pureZat` with those chain values zeroed. -/
theorem sum_ind_le_pureZat {uQ : ℚ} {actQ : ZMod 2049 → ℚ} (hu : 0 ≤ uQ) (hact : ∀ v, 0 ≤ actQ v)
    (cs : List (ZMod 2049)) (x0 : Site) (q : Finset Site → Prop) [DecidablePred q]
    (hq : ∀ S', q S' → x0 ∈ S' ∧ ∀ x ∈ S', cc x ∉ cs) :
    ∑ S' : Finset Site, (if q S' then pureWt (uQ : ℝ) (fun x => (actQ (cc x) : ℝ)) nxtRS S' else 0) ≤
      pureZat (uQ : ℝ) (fun x => (zeroAt actQ cs (cc x) : ℝ)) nxtRS x0 := by
  have hu' : (0 : ℝ) ≤ (uQ : ℝ) := by exact_mod_cast hu
  have ha' : ∀ x : Site, (0 : ℝ) ≤ ((zeroAt actQ cs (cc x) : ℚ) : ℝ) := fun x => by
    exact_mod_cast zeroAt_nonneg hact cs _
  unfold pureZat
  refine Finset.sum_le_sum fun S' _ => ?_
  by_cases hqS : q S'
  · obtain ⟨hx0, hav⟩ := hq S' hqS
    rw [if_pos hqS, if_pos hx0]
    have e : pureWt (uQ : ℝ) (fun x => (actQ (cc x) : ℝ)) nxtRS S' =
        pureWt (uQ : ℝ) (fun x => (zeroAt actQ cs (cc x) : ℝ)) nxtRS S' := by
      unfold pureWt
      rcases h : nxtRS S' with _ | l <;> simp only
      congr 1
      refine Finset.prod_congr rfl fun x hx => ?_
      unfold zeroAt
      rw [if_neg (hav x hx)]
    rw [e]
    exact le_rfl
  · rw [if_neg hqS]
    split_ifs
    · exact pureWt_nonneg hu' ha' nxtRS S'
    · exact le_rfl

theorem not_mem_map_cc {S' : Finset Site} (xs : List Site) (hxs : ∀ y ∈ xs, y ∉ S') :
    ∀ x ∈ S', cc x ∉ xs.map cc := by
  intro x hx hmem
  rw [List.mem_map] at hmem
  obtain ⟨y, hy, hyx⟩ := hmem
  exact hxs y hy (by rw [cc_inj hyx]; exact hx)

/-- The once-only flag as `1` plus `Xi - 1` times the first-occurrence indicators. -/
theorem flag_four_eq (Xi w : ℝ) (P1 P2 P3 P4 : Prop) [Decidable P1] [Decidable P2] [Decidable P3] [Decidable P4] :
    (if (¬ P1 ∧ ¬ P2 ∧ ¬ P3 ∧ ¬ P4) then (1 : ℝ) else Xi) * w =
      w + (Xi - 1) * ((if P1 then w else 0) + (if (¬ P1 ∧ P2) then w else 0) +
        (if (¬ P1 ∧ ¬ P2 ∧ P3) then w else 0) + (if (¬ P1 ∧ ¬ P2 ∧ ¬ P3 ∧ P4) then w else 0)) := by
  by_cases h1 : P1 <;> by_cases h2 : P2 <;> by_cases h3 : P3 <;> by_cases h4 : P4 <;> simp [h1, h2, h3, h4] <;> ring

theorem gasZ_le_formB {uQ : ℚ} {actQ : ZMod 2049 → ℚ} (hu : 0 ≤ uQ) (hu1 : uQ ≤ 1) (hact : ∀ v, 0 ≤ actQ v)
    {Xi : ℝ} (hXi : 1 ≤ Xi) (c1 c2 c3 c4 c : ZMod 2049) :
    gasZ (uQ : ℝ) Xi (fun x => (actQ (cc x) : ℝ)) {c1, c2, c3, c4} nxtRS ≤ formB uQ Xi actQ c1 c2 c3 c4 c := by
  obtain ⟨x1, rfl⟩ := cc_surj c1
  obtain ⟨x2, rfl⟩ := cc_surj c2
  obtain ⟨x3, rfl⟩ := cc_surj c3
  obtain ⟨x4, rfl⟩ := cc_surj c4
  have hu' : (0 : ℝ) ≤ (uQ : ℝ) := by exact_mod_cast hu
  have ha' : ∀ x : Site, (0 : ℝ) ≤ ((actQ (cc x) : ℚ) : ℝ) := fun x => by exact_mod_cast hact _
  have hex : ∀ (S' : Finset Site) (x : Site), (∃ y ∈ S', cc y = cc x) ↔ x ∈ S' := by
    intro S' x
    constructor
    · rintro ⟨y, hy, hyx⟩
      rw [← cc_inj hyx]
      exact hy
    · intro h
      exact ⟨x, h, rfl⟩
  set w : Finset Site → ℝ := pureWt (uQ : ℝ) (fun x => (actQ (cc x) : ℝ)) nxtRS with hw
  have hflag : gasZ (uQ : ℝ) Xi (fun x => (actQ (cc x) : ℝ)) {cc x1, cc x2, cc x3, cc x4} nxtRS =
      ∑ S' : Finset Site, (if (¬ x1 ∈ S' ∧ ¬ x2 ∈ S' ∧ ¬ x3 ∈ S' ∧ ¬ x4 ∈ S') then (1 : ℝ) else Xi) * w S' := by
    unfold gasZ
    refine Finset.sum_congr rfl fun S' _ => ?_
    simp only [hw]
    unfold pureWt
    rcases h : nxtRS S' with _ | l <;> simp only
    · simp
    · unfold gasWt
      simp only [xiW_four, hex]
      ring
  rw [hflag, Finset.sum_congr rfl (fun S' _ => flag_four_eq Xi (w S') (x1 ∈ S') (x2 ∈ S') (x3 ∈ S') (x4 ∈ S')),
    Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
  unfold formB
  have h0 : ∑ S' : Finset Site, w S' ≤ ((cutB uQ actQ c : ℚ) : ℝ) := by
    calc ∑ S' : Finset Site, w S' = pureZ (uQ : ℝ) (fun x => (actQ (cc x) : ℝ)) nxtRS := rfl
      _ ≤ _ := pureZ_le_Zcyc_RS hu hact c
      _ ≤ _ := by exact_mod_cast Zcyc_le_cutB hu hu1 hact c
  have h1 : ∑ S' : Finset Site, (if x1 ∈ S' then w S' else 0) ≤ ((forcedB uQ actQ [] (cc x1) : ℚ) : ℝ) :=
    (sum_ind_le_pureZat hu hact [] x1 _ fun S' h => ⟨h, fun x _ => List.not_mem_nil⟩).trans
      (pureZat_le_RS_B hu hu1 (zeroAt_nonneg hact []) x1)
  have h2 : ∑ S' : Finset Site, (if (¬ x1 ∈ S' ∧ x2 ∈ S') then w S' else 0) ≤
      ((forcedB uQ actQ [cc x1] (cc x2) : ℚ) : ℝ) :=
    (sum_ind_le_pureZat hu hact [cc x1] x2 _ fun S' h =>
      ⟨h.2, not_mem_map_cc [x1] (by simpa using h.1)⟩).trans
      (pureZat_le_RS_B hu hu1 (zeroAt_nonneg hact [cc x1]) x2)
  have h3 : ∑ S' : Finset Site, (if (¬ x1 ∈ S' ∧ ¬ x2 ∈ S' ∧ x3 ∈ S') then w S' else 0) ≤
      ((forcedB uQ actQ [cc x1, cc x2] (cc x3) : ℚ) : ℝ) :=
    (sum_ind_le_pureZat hu hact [cc x1, cc x2] x3 _ fun S' h =>
      ⟨h.2.2, not_mem_map_cc [x1, x2] (by simpa using And.intro h.1 h.2.1)⟩).trans
      (pureZat_le_RS_B hu hu1 (zeroAt_nonneg hact [cc x1, cc x2]) x3)
  have h4 : ∑ S' : Finset Site, (if (¬ x1 ∈ S' ∧ ¬ x2 ∈ S' ∧ ¬ x3 ∈ S' ∧ x4 ∈ S') then w S' else 0) ≤
      ((forcedB uQ actQ [cc x1, cc x2, cc x3] (cc x4) : ℚ) : ℝ) :=
    (sum_ind_le_pureZat hu hact [cc x1, cc x2, cc x3] x4 _ fun S' h =>
      ⟨h.2.2.2, not_mem_map_cc [x1, x2, x3] (by simpa using And.intro h.1 (And.intro h.2.1 h.2.2.1))⟩).trans
      (pureZat_le_RS_B hu hu1 (zeroAt_nonneg hact [cc x1, cc x2, cc x3]) x4)
  have hXi1 : (0 : ℝ) ≤ Xi - 1 := by linarith
  exact add_le_add h0 (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add h1 h2) h3) h4) hXi1)

/-! ### The assembled one-date step -/

/-- THE ONE-DATE STEP ASSEMBLED (K = 0 route, `nxt = nxtRS`).  The activities are rational, `siteAct S = actQ S o cc`.
The ratio hypothesis `hcert` is the certificate: for each admissible current slice `S` there are a far cut `c` (OrdFarSite),
a lower cut `c0` and a segmentation `ms` of the 2048 sites after `c0` such that the smaller of option A and form (b) is at
most the split lower bound times `Phi_s(S)`.  Its proof is a finite check with the per-type `f, th` table through
`cutB_le_cert`, `Z3b_cut_le` and `Z3_le_rel`. -/
theorem sliceStep_K0 (Lam kaps kapt Xi B : ℝ) (uQ : ℚ) (hu : 0 ≤ uQ) (hu1 : uQ ≤ 1) (hXi : 1 ≤ Xi) (hL : 0 ≤ Lam)
    (hks : 0 ≤ kaps) (As : Finset (ZMod 2049)) (c1 c2 c3 c4 : ZMod 2049) (orph : Site → ℝ) (rootKid : Finset Site)
    (cur : RunStruct) (actQ : Finset Site → ZMod 2049 → ℚ) (hact : ∀ S v, 0 ≤ actQ S v)
    (hA : ∀ S, siteAct kapt B orph rootKid S = fun x => ((actQ S (cc x) : ℚ) : ℝ))
    (hcert : ∀ (S : Finset Site) (l : List ℕ), cur S = some l → ∃ (c c0 : ZMod 2049) (ms : List ℕ), tot ms = 2048 ∧
      min (Xi * ((cutB uQ (actQ S) c : ℚ) : ℝ)) (formB uQ Xi (actQ S) c1 c2 c3 c4 c) ≤
        ((splitE uQ (fun k => actQ ∅ (c0 + (k : ZMod 2049))) ms 0 : ℚ) : ℝ) * slicePot Lam kaps Xi S As l) :
    SliceStep Lam kaps kapt Xi (uQ : ℝ) B As {c1, c2, c3, c4} orph rootKid cur nxtRS := by
  refine sliceStep_of_bounds Lam kaps kapt Xi (uQ : ℝ) B As {c1, c2, c3, c4} orph rootKid cur nxtRS
    (fun S l _ => slicePot_nonneg hL hks hXi S As l) ?_
  intro S l hS
  obtain ⟨c, c0, ms, hms, hmin⟩ := hcert S l hS
  refine ⟨_, _, ?_, ?_, hmin⟩
  · rw [hA S]
    exact le_min (gasZ_le_optA hu hu1 (hact S) hXi _ c) (gasZ_le_formB hu hu1 (hact S) hXi c1 c2 c3 c4 c)
  · unfold gasGam
    rw [hA ∅]
    refine le_trans ?_ (lineE_le_gasZ_RS hu (hact ∅) hXi _ c0)
    have := splitE_le (a := fun k : ℕ => actQ ∅ (c0 + (k : ZMod 2049))) hu (fun i => hact ∅ _) ms 0
    rw [hms] at this
    exact_mod_cast this

#print axioms gasZ_le_optA
#print axioms gasZ_le_formB
#print axioms sliceStep_K0
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
