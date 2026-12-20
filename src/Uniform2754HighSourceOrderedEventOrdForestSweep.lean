import Uniform2754HighSourceOrderedEventOrdForestGamma
import Uniform2754HighSourceOrderedEventOrdSliceAssembly

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert
noncomputable section
set_option maxHeartbeats 1200000

def units (v : ℕ) : ℚ := v / (G : ℚ)
def gasU : ℚ := 8628 / 100000

theorem up_le (x y : ℕ) (hy : 0 < y) : (x : ℚ) / y ≤ up x y := by
  apply (div_le_iff₀ (by positivity : (0:ℚ) < y)).mpr
  exact_mod_cast (Nat.lt_mul_div_succ x hy).le.trans_eq (Nat.mul_comm y (up x y))

theorem units_mul (x y : ℕ) : units x * units y ≤ units (up (x*y) G) := by
  have h := up_le (x*y) G (by decide)
  push_cast at h
  refine le_trans ?_ (div_le_div_of_nonneg_right h (by positivity : (0:ℚ) ≤ G))
  unfold units
  exact le_of_eq (by ring)

theorem units_U (x y : ℕ) :
    gasU * units x * units y ≤ units (up (8628*x*y) (100000*G)) := by
  have h := up_le (8628*x*y) (100000*G) (by decide)
  push_cast at h
  refine le_trans ?_ (div_le_div_of_nonneg_right h (by positivity : (0:ℚ) ≤ G))
  unfold gasU units
  exact le_of_eq (by ring)

theorem sweep_le (a : ℕ → ℕ) (b : ℚ × ℚ × ℚ)
    (hb : b.1 ≤ 1 ∧ b.2.1 ≤ 1 ∧ b.2.2 ≤ 1) (n i : ℕ) :
    let z := Z3b gasU (fun k => units (a k)) b n i
    let w := sweep a n i
    z.1 ≤ units w.1 ∧ z.2.1 ≤ units w.2.1 ∧ z.2.2 ≤ units w.2.2 := by
  induction n generalizing i with
  | zero => simpa [Z3b,sweep,units,G] using hb
  | succ n ih =>
    obtain ⟨he,ho,hp⟩ := ih (i+1)
    have hv := (mul_le_mul_of_nonneg_left hp (by unfold units; positivity :
      0 ≤ units (a i))).trans (units_mul _ _)
    have hu := (mul_le_mul_of_nonneg_left ho (by unfold gasU units; positivity :
      0 ≤ gasU * units (a i))).trans (units_U _ _)
    have plus (x y : ℕ) : units (x+y) = units x + units y := by
      simp [units,add_div]
    simp only [Z3b,sweep,plus]
    exact ⟨add_le_add he hu,hv,add_le_add he hv⟩


abbrev Coord := ZMod 2049

def activityQ (h : Bool) (t : ℕ) (shift v : Coord) : ℚ :=
  units ((rows h).actN t (v - shift).val)

theorem units_nonneg (x : ℕ) : 0 ≤ units x := by unfold units; positivity

def lineQ (a : ℕ → ℕ) (shift v : Coord) := units (a (v - shift).val)

def lineN (a : ℕ → ℕ) :=
  let b := sweep (fun i => a ((512+i)%2049)) 2048 0
  b.1 + up (a 511 * b.2.2) G

set_option maxRecDepth 10000 in
theorem cut_line (f : ℕ → ℕ) (s : Coord) :
    cutB gasU (lineQ f s) (s+512) ≤ units (lineN f) := by
  let a := f
  let line := fun i : ℕ => a ((512+i)%2049)
  have eq : (fun i : ℕ => lineQ f s (s+512+i)) = fun i => units (line i) := by
    funext i
    unfold lineQ
    rw [show s+512+(i:Coord)-s = ((↑(512+i : ℕ)) : Coord) by push_cast; ring,
      ZMod.val_natCast]
  have cut : lineQ f s (s+512-1) = units (a 511) := by
    unfold lineQ
    rw [show s+512-1-s = (511:Coord) by ring]
    rfl
  unfold cutB O2B
  rw [eq,cut,← Z3b_std]
  have plus (x y : ℕ) : units (x+y) = units x + units y := by simp [units,add_div]
  have bound (n : ℕ) : (Z3b gasU (fun i => units (line i)) (1,0,1) n 0).1 +
      units (a 511) * (Z3b gasU (fun i => units (line i)) (gasU,1,1) n 0).2.2 ≤
      units ((sweep line n 0).1 + up (a 511 * (sweep line n 0).2.2) G) := by
    rw [plus]
    have e := (sweep_le line (1,0,1) (by norm_num) n 0).1
    have o := (sweep_le line (gasU,1,1) (by norm_num [gasU]) n 0).2.2
    exact add_le_add e ((mul_le_mul_of_nonneg_left o
      (units_nonneg (a 511))).trans (units_mul _ _))
  unfold lineN
  dsimp only
  generalize (2048:ℕ) = m
  exact bound m

#print axioms cut_line
open Finset
theorem gas_line (f : ℕ → ℕ) (s : Coord) (a : Site → ℝ) (At : Finset Coord)
    (ha : ∀ x, 0 ≤ a x)
    (le : ∀ x, a x ≤ (lineQ f s (cc x) : ℝ))
    (hit : ∀ x, cc x ∈ At → a x * 6 ≤ (lineQ f s (cc x) : ℝ)) :
    gasZ (gasU : ℝ) 6 a At nxtRS ≤ (units (lineN f) : ℝ) := by
  classical
  let b := lineQ f s
  have hb : ∀ v, 0 ≤ b v := by intro v; unfold b lineQ units; positivity
  have hu : 0 ≤ gasU := by norm_num [gasU]
  have hu' : (0:ℝ) ≤ gasU := by exact_mod_cast hu
  refine le_trans (b := pureZ gasU (fun x => b (cc x)) nxtRS) ?_ ?_
  · unfold gasZ pureZ
    apply sum_le_sum
    intro S _
    cases nxtRS S with
    | none => exact le_rfl
    | some l =>
      simp only [gasWt,mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hu' _)
      by_cases m : Meet S At
      · simp only [xiW,xiInd,if_pos m,pow_one]
        obtain ⟨x,hx,hc⟩ := m
        rw [← mul_prod_erase S _ hx, ← mul_prod_erase S (fun x => (b (cc x) : ℝ)) hx,
          mul_right_comm]
        exact mul_le_mul (hit x hc) (prod_le_prod (fun i _ => ha i) (fun i _ => le i))
          (prod_nonneg fun i _ => ha i) ((ha x).trans (le x))
      · simp only [xiW,xiInd,if_neg m,pow_zero,mul_one]
        exact prod_le_prod (fun i _ => ha i) (fun i _ => le i)
  · refine (pureZ_le_Zcyc_RS hu hb (s+512)).trans ?_
    exact_mod_cast (Zcyc_le_cutB hu (by norm_num [gasU]) hb (s+512)).trans (cut_line f s)

#print axioms gas_line

theorem cut_le (h : Bool) (t : ℕ) (s : Coord) :
    cutB gasU (activityQ h t s) (s+512) ≤ units (gammaN h t) :=
  cut_line ((rows h).actN t) s

theorem gas_le (h : Bool) (t : ℕ) (s : Coord) (a : Site → ℝ) (At : Finset Coord)
    (ha : ∀ x, 0 ≤ a x)
    (le : ∀ x, a x ≤ (activityQ h t s (cc x) : ℝ))
    (hit : ∀ x, cc x ∈ At → a x * 6 ≤ (activityQ h t s (cc x) : ℝ)) :
    gasZ (gasU : ℝ) 6 a At nxtRS ≤ (units (gammaN h t) : ℝ) :=
  gas_line ((rows h).actN t) s a At ha le hit

#print axioms gas_le
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert
