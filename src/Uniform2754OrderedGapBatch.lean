import Uniform2754OrderedGapPass

-- Uniform2754OrderedGapCombine
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Forward
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000

private theorem pad {m N : ℕ} (f : ℕ → ℚ) (h : ∀ i, N ≤ i → f i = 0) :
    ∑ i ∈ range m, f i = ∑ i ∈ range N, if i < m then f i else 0 := by
  rw [←sum_filter,show (range N).filter (fun i => i < m) = range (min N m) by
    ext i;simp]
  symm
  apply sum_subset (range_mono (min_le_right ..))
  intro i hi no
  simp only [mem_range,lt_min_iff,not_and] at hi no
  exact h i (by omega)

def mass (n u a : ℕ) (w : Paired.Window) (m p t : ℕ) : ℚ :=
  let e := w.y-Arrival.bit w.ty
  let d := n-w.k-w.x-e
  if p < d+1 ∧ t < e+1 ∧ p+t < m then
    (((Arrival.top n u a w).coeff p:ℚ) *
      ((Arrival.line (Arrival.unit u a) ^ e).coeff t:ℚ)) / (den u a:ℚ)^(p+t)
  else 0

theorem mass_nn (n u a : ℕ) (w : Paired.Window) (m p t : ℕ) :
    0 ≤ mass n u a w m p t := by
  unfold mass
  dsimp only
  split <;> positivity

theorem mix_eq (n u a : ℕ) (w : Paired.Window) {m N : ℕ} (h : m ≤ N) (K : ℕ → ℕ → ℚ) :
    mix n u a w m K = ∑ p ∈ range N, ∑ t ∈ range N, mass n u a w m p t * K p t := by
  unfold mix
  dsimp only
  rw [pad (N:=N) _ (by
    intro p hp
    apply sum_eq_zero
    intro t _
    rw [if_neg (by omega),mul_zero])]
  refine sum_congr rfl fun p _ => ?_
  split
  · rename_i hp
    rw [pad (N:=N) _ (by
      intro t ht
      rw [if_neg (by omega),mul_zero])]
    refine sum_congr rfl fun t _ => ?_
    unfold mass
    dsimp only
    split_ifs <;> first | rfl | omega | simp
  rename_i hp
  simp [mass,hp]

/-- Age three affects the weights but disappears from the next window. -/
def forget (w : Paired.Window) : Paired.Window := {w with z:=0,tz:=0}

theorem deliver_forget (u a n : ℕ) (i : Bool) (w : Paired.Window)
    (F : Prices) (p t : ℕ) :
    deliver u a n i w F p t = deliver u a n i (forget w) F p t := by
  rfl

variable {ι : Type} (S : Finset ι) (v : ι → ℚ) (W : ι → Paired.Window) (cut : ι → ℕ)
    (n u a : ℕ)

def grouped (p t : ℕ) := ∑ j ∈ S, v j * mass n u a (W j) (cut j) p t

theorem combine {N : ℕ} (h : ∀ j ∈ S, cut j ≤ N) (i : Bool) (w : Paired.Window)
    (same : ∀ j ∈ S, forget (W j) = w) (F : Prices) (D : ℕ → ℚ) :
    (∑ j ∈ S, v j * fullMix n u a i (W j) (cut j) F D) =
      (∑ p ∈ range N, ∑ t ∈ range N, grouped S v W cut n u a p t * deliver u a n i w F p t) +
      ∑ j ∈ S, v j * remainder n u a (W j) (cut j) D := by
  simp only [fullMix,mul_add,sum_add_distrib]
  congr 1
  conv_rhs =>
    simp only [grouped,sum_mul]
    arg 2
    ext p
    rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  rw [mix_eq _ _ _ _ (h j hj)]
  simp only [mul_sum,mul_assoc]
  refine sum_congr rfl fun p _ => sum_congr rfl fun t _ => ?_
  rw [deliver_forget u a n i (W j),same j hj]

#print axioms combine
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Forward

-- Uniform2754OrderedGapCombineStep
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Forward
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000

theorem kernel_nn (u a n k : ℕ) (i : Bool) (z : Port) (s p t : ℕ) :
    0 ≤ fullKernel u a n k i z s p t := by
  unfold fullKernel Arrival.transformed
  exact sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (flow_nn ..)

theorem deliver_nn (u a n : ℕ) (i : Bool) (w : Paired.Window) (F : Prices)
    (nn : ∀ j v, 0 ≤ F j v) (p t : ℕ) :
    0 ≤ deliver u a n i w F p t := by
  unfold deliver
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (kernel_nn ..) (nn ..)

theorem remainder_nn (n u a : ℕ) (w : Paired.Window) (m : ℕ)
    {D : ℕ → ℚ} (dn : ∀ t, 0 ≤ D t) : 0 ≤ remainder n u a w m D := by
  unfold remainder
  refine sum_nonneg fun r _ => ?_
  split
  · exact le_rfl
  have pos : 0 ≤ stateRate n u a w := by
    unfold stateRate startRate present
    split_ifs <;> positivity
  exact mul_nonneg (by positivity) (dn _)

theorem chosen {n u a m : ℕ} {P : Policy} {i : Bool} {w : Paired.Window}
    (h : P a i w = some m) {F : Prices} {D : ℕ → ℚ}
    (dn : ∀ t, 0 ≤ D t) (fn : ∀ j v, 0 ≤ F j v) :
    dispatch n u a P F D i w ≤ fullMix n u a i w m F D := by
  have nn : 0 ≤ fullMix n u a i w m F D := by
    unfold fullMix
    rw [mix_eq _ _ _ _ (le_refl m)]
    exact add_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
      mul_nonneg (mass_nn ..) (deliver_nn _ _ _ _ _ _ fn _ _)) (remainder_nn _ _ _ _ _ dn)
  rw [dispatch,h,chooseCost,max_eq_right nn]
  exact min_le_right ..

variable {ι : Type} {n u a : ℕ} {P : Policy}
    (S : Finset ι) (v : ι → ℚ) (W : ι → Paired.Window) (cut : ι → ℕ)

def incoming (i : Bool) : Bill := fun F _ => ∑ j ∈ S, v j * F i (W j)

def outgoing (n u a N : ℕ) (i : Bool) (w : Paired.Window) : Bill := fun F D =>
  (∑ p ∈ range N, ∑ t ∈ range N, grouped S v W cut n u a p t * deliver u a n i w F p t) +
    ∑ j ∈ S, v j * remainder n u a (W j) (cut j) D

theorem group_step {N : ℕ} {i : Bool} {w : Paired.Window}
    (nn : ∀ j ∈ S, 0 ≤ v j)
    (h : ∀ j ∈ S, cut j ≤ N) (same : ∀ j ∈ S, forget (W j) = w)
    (plan : ∀ j ∈ S, P a i (W j) = some (cut j)) :
    Step n u a P (incoming S v W i) (outgoing S v W cut n u a N i w) := by
  intro F D dn _ cap
  unfold outgoing incoming
  rw [←combine S v W cut n u a h i w same F D]
  exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
    (chosen (plan j hj) dn (fun o z => (cap o z).1)) (nn j hj)

theorem Step.sum {X Y : ι → Bill} (step : ∀ j ∈ S, Step n u a P (X j) (Y j)) :
    Step n u a P (fun F D => ∑ j ∈ S, X j F D) (fun F D => ∑ j ∈ S, Y j F D) :=
  fun F D dn dm cap => sum_le_sum fun j hj => step j hj F D dn dm cap

theorem Step.add {X Y Z T : Bill} (s : Step n u a P X Y) (t : Step n u a P Z T) :
    Step n u a P (fun F D => X F D + Z F D) (fun F D => Y F D + T F D) :=
  fun F D dn dm cap => add_le_add (s F D dn dm cap) (t F D dn dm cap)

#print axioms group_step
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Forward
