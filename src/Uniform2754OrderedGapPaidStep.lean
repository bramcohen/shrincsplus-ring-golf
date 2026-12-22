import Mathlib.Algebra.Polynomial.Inductions
import Uniform2754OrderedGapDirected
import Uniform2754OrderedGapSlice

-- Uniform2754OrderedGapBridge
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Forward
open Contacts Paths Batch Finset Polynomial
open _root_.Uniform2754.Small.Packed.Columns _root_.Uniform2754.Small.Packed.Columns.Directed
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 12000

private theorem line_power (h n t : ℕ) :
    (Arrival.line h ^ n).coeff t = n.choose t * h^t := by
  have eq : Arrival.line h ^ n =
      ((Polynomial.X+C 1)^n).comp (C h * Polynomial.X) := by
    rw [pow_comp,add_comp,X_comp,C_comp,Arrival.line,map_one,add_comm]
  rw [eq,comp_C_mul_X_coeff,coeff_X_add_C_pow,Nat.cast_id,one_pow]
  ring

variable {u a : ℕ}

theorem latePart_eq (hu : Width u) (ha : a < 11) (w : Paired.Window) (t : ℕ) :
    latePart u a w t = ((w.y-Arrival.bit w.ty).choose t:ℚ) / 2048^t := by
  have valid := validUnit hu ha
  have e : den u a = Arrival.unit u a * 2048 := by
    have := Nat.mul_div_cancel' valid.2
    unfold Arrival.unit
    omega
  have hp : 0 < Arrival.unit u a := by
    have := valid.1
    omega
  unfold latePart
  dsimp only
  split
  · rw [line_power,e]
    push_cast
    rw [mul_pow]
    have pos : (0:ℚ) < Arrival.unit u a := by exact_mod_cast hp
    field_simp
  · rw [Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero,zero_div]

theorem latePart_bound (hu : Width u) (ha : a < 11) (w : Paired.Window)
    {p t r h : ℕ} {x : ℚ} (hx : x ≤ Directed.raw p t r)
    (cert : r * (w.y-Arrival.bit w.ty).choose t ≤ h * 128^t) :
    latePart u a w t * x ≤ kernel p h := by
  rw [latePart_eq hu ha]
  exact late_bound hx cert

theorem headPart_bound (hu : Width u) (ha : a < 11) (w : Paired.Window)
    {n p x : ℕ} (cert : (Arrival.top n u a w).coeff p * (2^68 * 32^p) ≤ x * (den u a)^p) :
    headPart n u a w p ≤ Directed.head p x := by
  unfold headPart
  split
  · have h := (validUnit hu ha).1
    simpa only [Nat.cast_pow] using head_bound (pow_pos h p) cert
  · unfold Directed.head
    positivity

#print axioms latePart_bound
#print axioms headPart_bound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Forward

-- Uniform2754OrderedGapByPort
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Forward
open Contacts Paths Batch Finset
noncomputable section
set_option maxHeartbeats 3800000
set_option maxRecDepth 14000

private theorem shift (m p : ℕ) (hp : p < m) (f : ℕ → ℚ) :
    (∑ t ∈ range (m-p), f t) = ∑ r ∈ range m, if p ≤ r then f (r-p) else 0 := by
  let g := fun r => if p ≤ r then f (r-p) else 0
  have h := sum_range_add g p (m-p)
  rw [Nat.add_sub_of_le hp.le] at h
  have z : ∑ r ∈ range p, g r = 0 :=
    sum_eq_zero fun r hr => if_neg (not_le.mpr (mem_range.mp hr))
  change _ = ∑ r ∈ range m, g r
  rw [h,z,zero_add]
  simp [g]

def laneCost (n u a : ℕ) (i : Bool) (w : Paired.Window)
    (z : Port) (d r p : ℕ) : ℚ :=
  if p ≤ r then latePart u a w (r-p) * fullKernel u a n w.k i z d p (r-p) else 0

def flows (n u a m : ℕ) (i : Bool) (w : Paired.Window)
    (x : ℕ → ℚ) (z : Port) (d r : ℕ) :=
  ∑ p ∈ range m, x p * laneCost n u a i w z d r p

theorem by_port (n u a m : ℕ) (i : Bool) (w : Paired.Window) (x : ℕ → ℚ) (F : Prices) :
    (∑ p ∈ range m, x p * slice n u a m i w F p) =
    ∑ r ∈ range m, ∑ z : Port, ∑ d ∈ range (n+1),
      flows n u a m i w x z d r * F z.1 (Single.scatter w n (w.k+r) d z.2) := by
  simp only [flows,sum_mul]
  conv_rhs =>
    enter [2,r,2,z]
    rw [sum_comm]
  conv_rhs =>
    enter [2,r]
    rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun p hp => ?_
  rw [slice,shift m p (mem_range.mp hp),mul_sum]
  refine sum_congr rfl fun r hr => ?_
  by_cases h : p ≤ r
  · simp only [if_pos h,laneCost,deliver,mul_sum,show w.k+p+(r-p)=w.k+r by omega,mul_assoc]
  · simp [laneCost,h]

#print axioms by_port
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Forward

-- Uniform2754OrderedGapPaidPort
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Forward
open Contacts Paths Batch Finset
open _root_.Uniform2754.Small.Packed.Columns
open _root_.Uniform2754.Small.Packed.Columns.Directed
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 14000

variable {s m n u a : ℕ} {i : Bool} {w : Paired.Window}
    {v : ℕ → ℕ} {A : ℕ → ℕ → ℕ} {W : ℕ → Paired.Window}

theorem lane_bound (hu : Width u) (ha : a < 11)
    (fit : Bounded s m (fun p j => v j * A j p))
    (top : ∀ j < s, ∀ p < m, headPart n u a (W j) p ≤ Directed.head p (A j p))
    {N : ℕ} {K : ℕ → ℕ → ℕ} (size : ∀ p < m, ∀ j < N, K p j ≤ 2^64)
    {l : ℕ} (hl : l < N)
    {z : Port} {d r : ℕ}
    (cert : ∀ p < m, p ≤ r →
      latePart u a w (r-p) * fullKernel u a n w.k i z d p (r-p) ≤ Directed.kernel p (K p l)) :
    flows n u a m i w (column (range s) (fun j => Directed.state (v j)) W n u a) z d r ≤
    Directed.bill (_root_.Uniform2754.Small.Packed.limb _root_.Uniform2754.Small.Packed.Columns.base (_root_.Uniform2754.Small.Packed.Columns.scatter s m
      (_root_.Uniform2754.Small.Packed.Columns.word _root_.Uniform2754.Small.Packed.Columns.base s m (fun p j => v j * A j p))
      (fun p => _root_.Alias29.Radix.encode _root_.Uniform2754.Small.Packed.Columns.base N (K p))) l) := by
  unfold flows column
  apply Directed.scatter_le fit top size hl
  · intro p _
    unfold laneCost
    split
    · rw [latePart_eq hu ha]
      exact mul_nonneg (by positivity) (kernel_nn ..)
    · exact le_rfl
  · intro p hp
    unfold laneCost
    split
    · exact cert p hp ‹_›
    · unfold Directed.kernel
      positivity

def carry (n : ℕ) (w : Paired.Window) (o : Bool) (v : ℕ) (keep : Bool)
    (F : Prices) (D : ℕ → ℚ) :=
  if keep then Directed.state v * F o w
  else Directed.bill v * D (min n (recentCount w))

theorem carry_bound {x v : ℕ} {o kept : Bool} {F : Prices} {D : ℕ → ℚ}
    (cap : ∀ i w, 0 ≤ F i w ∧ F i w ≤ D (min n (recentCount w)))
    (cert : if kept then x ≤ v*2^129 else x ≤ v) :
    Directed.bill x * F o w ≤ carry n w o v kept F D := by
  unfold carry
  split
  · rename_i h
    rw [if_pos h] at cert
    exact mul_le_mul_of_nonneg_right (state_bound cert) (cap o w).1
  · rename_i h
    rw [if_neg h] at cert
    have le : Directed.bill x ≤ Directed.bill v := by
      unfold Directed.bill
      exact div_le_div_of_nonneg_right (by exact_mod_cast cert) (by positivity)
    exact mul_le_mul le (cap o w).2 (cap o w).1 (by unfold Directed.bill; positivity)

theorem billed_step {P : Policy}
    (same : ∀ j ∈ range s, forget (W j) = w)
    (plan : ∀ j ∈ range s, P a i (W j) = some m)
    (pay : ℕ → Port → ℕ → ℕ) (kept : ℕ → Port → ℕ → Bool)
    (bound : ∀ r < m, ∀ z : Port, ∀ d ≤ n, ∃ x : ℕ,
      flows n u a m i w (column (range s) (fun j => Directed.state (v j)) W n u a) z d r ≤
        Directed.bill x ∧ (if kept r z d then x ≤ pay r z d * 2^129 else x ≤ pay r z d)) :
    Step n u a P (incoming (range s) (fun j => Directed.state (v j)) W i)
      (fun F D =>
        (∑ r ∈ range m, ∑ z : Port, ∑ d ∈ range (n+1),
          carry n (Single.scatter w n (w.k+r) d z.2) z.1 (pay r z d) (kept r z d) F D) +
        ∑ j ∈ range s, Directed.state (v j) * remainder n u a (W j) m D) := by
  intro F D dn dm cap
  have e := slice_step (range s) (fun j => Directed.state (v j)) W n u a
    (fun j _ => by unfold Directed.state;positivity) same plan F D dn dm cap
  refine e.trans ?_
  dsimp only
  rw [by_port]
  refine add_le_add ?_ le_rfl
  refine sum_le_sum fun r hr => sum_le_sum fun z _ => sum_le_sum fun d hd => ?_
  obtain ⟨x,cost,h⟩ := bound r (mem_range.mp hr) z d (Nat.le_of_lt_succ (mem_range.mp hd))
  exact (mul_le_mul_of_nonneg_right cost (cap _ _).1).trans (carry_bound cap h)

#print axioms billed_step

#print axioms lane_bound
#print axioms carry_bound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Forward

-- Uniform2754OrderedGapTerminalPay
namespace Uniform2754.Small.Packed.Columns.Directed
open Finset
noncomputable section
set_option maxHeartbeats 2600000

/-- All contributing triples have a unique digit. A price can therefore
be applied after extraction, including when the final tier is saturated. -/
theorem by_digit (s m : ℕ) (g : ℕ → ℕ → ℕ → ℚ) (C : ℕ → ℚ) :
    (∑ p ∈ range m, ∑ z ∈ range s, ∑ t ∈ range (m-p), g p z t * C (z+p+t)) =
    ∑ d ∈ range (s+m-1), (∑ p ∈ range m, ∑ z ∈ range s, ∑ t ∈ range (m-p),
      if z+p+t=d then g p z t else 0) * C d := by
  simp only [sum_mul,ite_mul,zero_mul]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun p hp => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun z hz => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun t ht => ?_
  simp only [mem_range] at hp hz ht
  simp [sum_ite_eq,show z+p+t < s+m-1 by omega]

theorem short_price {s m : ℕ} {v : ℕ → ℕ} {A : ℕ → ℕ → ℕ} {X : ℕ → ℕ → ℚ}
    (fit : Bounded s m (fun p z => v z * A z p))
    (top : ∀ z < s, ∀ p < m, X z p ≤ head p (A z p))
    {H : ℕ → ℕ → ℕ → ℕ} (size : ∀ c < 2, ∀ p < m, ∀ t < m-p, H c p t ≤ 2^64)
    {c : ℕ} (hc : c < 2) {Y : ℕ → ℕ → ℚ}
    (positive : ∀ p < m, ∀ t < m-p, 0 ≤ Y p t)
    (bound : ∀ p < m, ∀ t < m-p, Y p t ≤ kernel p (H c p t))
    {C : ℕ → ℚ} (nn : ∀ d < s+m-1, 0 ≤ C d) :
    (∑ p ∈ range m, ∑ z ∈ range s, ∑ t ∈ range (m-p),
      state (v z) * X z p * Y p t * C (z+p+t)) ≤
    ∑ d ∈ range (s+m-1), bill (limb base (packedShort base s m
      (word base s m (fun p z => v z * A z p)) H) (d+c*(s+m-1))) * C d := by
  rw [by_digit s m (fun p z t => state (v z) * X z p * Y p t) C]
  exact sum_le_sum fun d hd => mul_le_mul_of_nonneg_right
    (short_le fit top size hc (mem_range.mp hd) positive bound) (nn d (mem_range.mp hd))

#print axioms short_price
end
end Uniform2754.Small.Packed.Columns.Directed
