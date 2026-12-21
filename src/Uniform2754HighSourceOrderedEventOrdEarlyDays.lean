import Uniform2754HighSourceOrderedEventOrdEarlyShort

/-! Separate the optional dates before applying a scalar budget. The
empty assignment is worth at least one on the retained dates alone. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route.Early
open Finset RunChain ForestMass ForestJoint
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

variable {R : ℕ → Slice} {E F : Field} {b d : ℕ → ℚ} {r s : Pin → ℝ}
  {A W : Finset Pin} {L : ℝ}

def days : Finset (Fin 47) := univ.filter fun t => 11 ≤ t.val ∧ t.val ≤ 13

def localDays (R : ℕ → Slice) (b : ℕ → ℚ) (r : Pin → ℝ) (A : Finset Pin) :=
  ∏ i ∈ days, ∑ Y ∈ allowed R 36 A i.val, dayWeight b r A i.val Y

def InDays (A : Finset Pin) := ∀ p ∈ A, 11 ≤ p.1 ∧ p.1 ≤ 13

theorem day_one (hb : ∀ t, 0 ≤ b t) (hr : ∀ p, 0 ≤ r p) (t : ℕ) :
    1 ≤ ∑ Y ∈ allowed R 36 ∅ t, dayWeight b r ∅ t Y := by
  have hm : (∅ : Slice) ∈ allowed R 36 ∅ t := by simp [allowed]
  have h := single_le_sum (f := dayWeight b r ∅ t)
    (fun Y _ => day_nonneg b r hb hr ∅ t Y) hm
  simpa [dayWeight] using h

theorem local_nn (hb : ∀ t, 0 ≤ b t) (hr : ∀ p, 0 ≤ r p) :
    0 ≤ localDays R b r A :=
  prod_nonneg fun _ _ => sum_nonneg fun _ _ => day_nonneg b r hb hr _ _ _

theorem local_one (hb : ∀ t, 0 ≤ b t) (hr : ∀ p, 0 ≤ r p) :
    1 ≤ localDays R b r ∅ := by
  unfold localDays
  exact one_le_prod (fun i _ => day_one hb hr _)

theorem split_days (hb : ∀ t, 0 ≤ b t) (hr : ∀ p, 0 ≤ r p) (ha : InDays A)
    (hz : forced R b r 46 36 ∅ ≤ L) :
    forced R b r 46 36 A ≤ L * localDays R b r A := by
  let D := fun P i => ∑ Y ∈ allowed R 36 P i, dayWeight b r P i Y
  have hout (i : Fin 47) (hi : i ∈ univ \ days) : D A i.val = D ∅ i.val := by
    have hn (x : Site) : (i.val,x) ∉ A := fun h =>
      (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _,ha _ h⟩)
    simp [D,allowed,dayWeight,hn]
  have hsplit (P : Finset Pin) :
      forced R b r 46 36 P = (∏ i ∈ univ \ days, D P i.val) * localDays R b r P := by
    unfold localDays
    change (∏ i : Fin 47, D P i.val) = _ * ∏ i ∈ days, D P i.val
    rw [prod_sdiff (subset_univ days)]
  rw [hsplit, prod_congr rfl hout]
  refine mul_le_mul_of_nonneg_right (le_trans ?_ hz) (local_nn hb hr)
  rw [hsplit]
  exact le_mul_of_one_le_right
    (prod_nonneg fun _ _ => sum_nonneg fun _ _ => day_nonneg b r hb hr _ _ _) (local_one hb hr)

theorem unit_prod {ι : Type} [DecidableEq ι] (S : Finset ι) (f : ι → PinFlow Pin)
    (h : ∀ i ∈ S, (f i).coeff ∅ = 1) : (∏ i ∈ S, f i).coeff ∅ = 1 := by
  induction S using Finset.induction_on with
  | empty => simp [one_coeff]
  | insert i S hi ih =>
    rw [prod_insert hi,mul_coeff_empty,h i (mem_insert_self _ _),
      ih (fun j hj => h j (mem_insert_of_mem hj)),one_mul]

theorem relaxed_empty : relaxed R E 46 ∅ = 1 := by
  rw [relaxed_live]
  refine unit_prod _ _ fun t _ => unit_prod _ _ fun x _ => unit_prod _ _ fun c _ => ?_
  rw [add_coeff,one_coeff,live_empty]
  simp

variable {path : ℕ → Site} {bit : ℕ → Bool}
  (hp : ∀ t, path (t+1) = step (path t) (bit t)) (h0 : path 0 = 0)
local notation "Q" => fullRoots path bit

def shortMass (path : ℕ → Site) (bit : ℕ → Bool) (F : Field) (d : ℕ → ℚ)
    (s : Pin → ℝ) (A : Finset Pin) :=
  ((shortChoices (fullRoots path bit) F A (starts8 path bit)).map (Choice.score A)).sum * localDays (fullRoots path bit) d s A

include hp h0 in
theorem short_window {I : Finset (Family 46)}
    (he : ∀ t x, 0 ≤ E t x) (hef : ∀ t x, E t x ≤ F t x) (hup : ∀ t x, F t x ≤ 1)
    (hb : ∀ t, 0 ≤ b t) (hbd : ∀ t, b t ≤ d t)
    (hr : ∀ i, 0 ≤ r i) (hrs : ∀ i, r i ≤ s i)
    (hw : InDays W) (hL : 0 ≤ L) (hz : forced Q d s 46 36 ∅ ≤ L) :
    (∑ A ∈ (clusters I).filter (· ⊆ W), shared Q E 46 A * forced Q b r 46 36 A) ≤
      L * ((∑ A ∈ W.powerset, shortMass path bit F d s A) - 1) := by
  have hd t := (hb t).trans (hbd t)
  have hs i := (hr i).trans (hrs i)
  have hf t x := (he t x).trans (hef t x)
  have hscore (A : Finset Pin) (ha : InDays A) :=
    short_score (A := A) hp h0 hf hup (fun p h => lt_of_lt_of_le (by decide) (ha p h).1)
      (fun p h => (ha p h).2)
  have hnn (A : Finset Pin) : 0 ≤ relaxed Q F 46 A :=
    le_trans (coeff_nonneg (zeroBundles_nonneg he) A) (shared_le he hef A)
  have hu : 1 ≤ shortMass path bit F d s ∅ := by
    have h := hscore ∅ (by simp [InDays])
    rw [relaxed_empty] at h
    exact one_le_mul_of_one_le_of_one_le h (local_one hd hs)
  have hle := window_bound (I:=I) (W:=W) (R:=Q) (n:=36) he hef hb hbd hr hrs
  have hcmp : (∑ A ∈ W.powerset, mass Q F d s 46 36 A) ≤
      1 + L * ((∑ A ∈ W.powerset, shortMass path bit F d s A) - 1) := by
    rw [← add_sum_erase _ _ ((mem_powerset.mpr (empty_subset W))),
      ← add_sum_erase _ (shortMass path bit F d s) ((mem_powerset.mpr (empty_subset W)))]
    have hrest : (∑ A ∈ W.powerset.erase ∅, mass Q F d s 46 36 A) ≤
        L * ∑ A ∈ W.powerset.erase ∅, shortMass path bit F d s A := by
      rw [mul_sum]
      refine sum_le_sum fun A h => ?_
      obtain ⟨hne, hm⟩ := mem_erase.mp h
      have ha : InDays A := fun p h => hw p (mem_powerset.mp hm h)
      rw [mass,if_neg hne,shortMass, mul_left_comm L]
      exact mul_le_mul (hscore A ha) (split_days hd hs ha hz)
        (prod_nonneg fun _ _ => sum_nonneg fun _ _ => day_nonneg d s hd hs _ _ _)
        ((hnn A).trans (hscore A ha))
    rw [mass,if_pos rfl]
    exact add_le_add le_rfl (hrest.trans (mul_le_mul_of_nonneg_left (by linarith) hL))
  exact le_of_add_le_add_left (hle.trans hcmp)

#print axioms short_window
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route.Early
