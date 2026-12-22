import Uniform2754OrderedGapBatch
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Forward
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000

def headPart (n u a : ℕ) (w : Paired.Window) (p : ℕ) :=
  if p < n-w.k-w.x-(w.y-Arrival.bit w.ty)+1 then
    ((Arrival.top n u a w).coeff p:ℚ) / (den u a:ℚ)^p else 0

def latePart (u a : ℕ) (w : Paired.Window) (t : ℕ) :=
  let e := w.y-Arrival.bit w.ty
  if t < e+1 then
    ((Arrival.line (Arrival.unit u a) ^ e).coeff t:ℚ) / (den u a:ℚ)^t else 0

theorem mass_eq (n u a : ℕ) (w : Paired.Window) (m p t : ℕ) :
    mass n u a w m p t =
      headPart n u a w p * (if p+t < m then latePart u a (forget w) t else 0) := by
  simp only [mass,headPart,latePart,forget,pow_add]
  by_cases hp : p < n-w.k-w.x-(w.y-Arrival.bit w.ty)+1 <;>
    by_cases ht : t < w.y-Arrival.bit w.ty+1 <;>
    by_cases hr : p+t < m <;> simp [hp,ht,hr,div_mul_div_comm]

variable {ι : Type} (S : Finset ι) (v : ι → ℚ) (W : ι → Paired.Window)
    (n u a : ℕ)

/-- Share this coefficient across every late count and outgoing port. -/
def column (p : ℕ) := ∑ j ∈ S, v j * headPart n u a (W j) p

theorem grouped_eq {w : Paired.Window} (same : ∀ j ∈ S, forget (W j) = w) (m p t : ℕ) :
    grouped S v W (fun _ => m) n u a p t =
      column S v W n u a p * (if p+t < m then latePart u a w t else 0) := by
  unfold grouped column
  rw [sum_mul]
  exact sum_congr rfl fun j hj => by rw [mass_eq,same j hj,mul_assoc]

def slice (n u a m : ℕ) (i : Bool) (w : Paired.Window) (F : Prices) (p : ℕ) :=
  ∑ t ∈ range (m-p), latePart u a w t * deliver u a n i w F p t

theorem outgoing_eq {w : Paired.Window} (same : ∀ j ∈ S, forget (W j) = w)
    (i : Bool) (m : ℕ) (F : Prices) (D : ℕ → ℚ) :
    outgoing S v W (fun _ => m) n u a m i w F D =
      (∑ p ∈ range m, column S v W n u a p * slice n u a m i w F p) +
        ∑ j ∈ S, v j * remainder n u a (W j) m D := by
  unfold outgoing
  congr 1
  refine sum_congr rfl fun p _ => ?_
  simp only [grouped_eq S v W n u a same,mul_assoc,ite_mul,zero_mul,←mul_sum]
  rw [←sum_filter,show (range m).filter (fun t => p+t < m) = range (m-p) by
    ext t;simp only [mem_filter,mem_range];omega]
  rfl

theorem slice_step {w : Paired.Window} {i : Bool} {m : ℕ} {P : Policy}
    (nn : ∀ j ∈ S, 0 ≤ v j) (same : ∀ j ∈ S, forget (W j) = w)
    (plan : ∀ j ∈ S, P a i (W j) = some m) :
    Step n u a P (incoming S v W i) (fun F D =>
      (∑ p ∈ range m, column S v W n u a p * slice n u a m i w F p) +
        ∑ j ∈ S, v j * remainder n u a (W j) m D) := by
  intro F D dn dm cap
  dsimp only
  rw [←outgoing_eq S v W n u a same i m F D]
  exact group_step S v W (fun _ => m) nn (fun _ _ => le_rfl) same plan F D dn dm cap

#print axioms slice_step
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Forward
