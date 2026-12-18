import Uniform2754ChainLateProofProfile
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

theorem Profile.coeffNN (p : Profile) (n d : ℕ) : 0 ≤ p.coeff n d := by
  rw [← p.evaluate,orderedCost,subsetCost]
  apply mul_nonneg (by positivity)
  refine sum_nonneg fun s _ => prod_nonneg fun a _ => ?_
  unfold Profile.rate
  split_ifs <;> norm_num

def Profile.covers (p : Profile) (v : Population k n j x) :=
  ∃ e : Equiv.Perm (Fin n), ∀ a, v.base a ≤ p.rate (e a).val

def Profile.quote (p : Profile) (k : Fin 3) (n j d : ℕ) :=
  p.coeff n d * degreeScale k.val (j+1)^d

theorem Profile.quoteNN (p : Profile) (k : Fin 3) (n j d : ℕ) :
    0 ≤ p.quote k n j d :=
  mul_nonneg (p.coeffNN n d) (pow_nonneg (le_trans zero_le_one (le_max_left ..)) _)

theorem Profile.bound {p : Profile} {v : Population k n j x} (hp : p.covers v) (d : ℕ) :
    v.price d ≤ probability (history v.H) * 2 * p.quote k n j d := by
  obtain ⟨e,h⟩ := hp
  unfold Population.price Profile.quote
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (probNN _) (by norm_num))
  rw [← p.permuted e,←scaleProd,orderedCost,orderedCost]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold subsetCost
  refine sum_le_sum fun t _ => prod_le_prod (fun a _ => v.rateNN a) (fun a _ => ?_)
  have nn : 0 ≤ degreeScale k.val (j+1) := le_trans zero_le_one (le_max_left ..)
  unfold Population.unit
  calc
    _ ≤ p.rate (e a).val * (degreeScale k.val (j+1)/2048) :=
      mul_le_mul_of_nonneg_right (h a) (by positivity)
    _ = _ := by ring

#print axioms Profile.bound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
