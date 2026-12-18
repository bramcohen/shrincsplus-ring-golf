import Uniform2754ChainLateProofFactorial
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

variable {B : Type} [Fintype B] [DecidableEq B]

def multinomialWeight (n : ℕ) (h : B → ℕ) (rate : B → ℚ) :=
  (Nat.factorial n : ℚ) * ∏ v, rate v ^ h v / (Nat.factorial (h v) : ℚ)

theorem countPrice (n : ℕ) (h : B → ℕ) (m : h ∈ bins n B) (P : ℚ) (pos : 0 ≤ P)
    (a t : B → ℚ) (nn : ∀ v, 0 ≤ a v) (up : ∀ v, a v ≤ t v) :
    (classSize n h : ℚ) * (P * ∏ v, a v ^ h v) ≤ P * multinomialWeight n h t := by
  have fee : (classSize n h : ℚ) ≤ (Nat.factorial n : ℚ) /
      ∏ v, (Nat.factorial (h v) : ℚ) := by
    apply (le_div_iff₀ (prod_pos (fun v _ => by exact_mod_cast Nat.factorial_pos (h v)))).mpr
    have g := factorialBound n h m
    exact_mod_cast g
  unfold multinomialWeight
  rw [prod_div_distrib]
  have d : (classSize n h : ℚ) * (P * ∏ v, a v ^ h v) ≤
      ((Nat.factorial n : ℚ) / ∏ v, (Nat.factorial (h v) : ℚ)) * (P * ∏ v, t v ^ h v) :=
    mul_le_mul fee (mul_le_mul_of_nonneg_left
    (prod_le_prod (fun v _ => pow_nonneg (nn v) (h v))
      (fun v _ => pow_le_pow_left₀ (nn v) (up v) (h v))) pos)
      (mul_nonneg pos (prod_nonneg fun v _ => pow_nonneg (nn v) (h v)))
      ((Nat.cast_nonneg _).trans fee)
  exact d.trans_eq (by ring)

theorem multisetCensus (k : Fin 3) (hn : 0<n) (hj : j<44) (p : Profile)
    (code : Ticket → Ticket → ℕ → B) (P : Ticket → (B → ℕ) → ℚ)
    (nn : ∀ x h, 0 ≤ P x h)
    (upper : ∀ x (y : Bucket n), ∀ r ∈ freeEnds k x y j p,
      freeCost k x y j p r ≤ P x (freq (fun i => code x (y i) (r i))))
    (rate : Ticket → B → ℚ)
    (up : ∀ x v, avg (wordMultiplicity k x j (code x) v) ≤ rate x v) :
    census k hn hj p ≤ Load.unitCap k * avg (fun x =>
      ∑ h ∈ bins n B, P x h * multinomialWeight n h (rate x)) := by
  refine le_trans (histogramCensus k hn hj p code P nn upper) ?_
  apply mul_le_mul_of_nonneg_left _ (Load.capPos _)
  apply avgMono
  intro x
  apply sum_le_sum
  intro h m
  apply countPrice n h m _ (nn x h) _ _ _ (up x)
  intro v
  exact div_nonneg (sum_nonneg (fun y _ => Nat.cast_nonneg _)) (Nat.cast_nonneg _)
#print axioms multisetCensus
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
