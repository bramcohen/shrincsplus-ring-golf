import Uniform2754ImagesContext
namespace Alias29.U2754.Images.Bank
open Uniform2754.Calls Uniform2754.Calls.Fixed ShrincsGolf
open Uniform2754.Calls.Hypertree (Policy Path TopTable State topCalls)
open Finset BigOperators ShrincsGolfCandidate.Match
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 35000
variable {H : Type} (d : Context → Policy H owner) (defaults : Context → Path)
    (n : ℕ) (initial : Context → TopTable → State H)

private theorem below_all {A : Type} [Fintype A] [Nonempty A] (f : A → ℝ)
    {b : ℝ} (hb : ∀ x, f x < b) : (𝔼 x, f x) < b := by
  obtain ⟨r,_,h⟩ := exists_max_image univ f univ_nonempty
  calc
    _ ≤ 𝔼 _ : A, f r := ex_le_ex (fun y => h y (mem_univ y))
    _ = f r := by rw [Fintype.expect_const]
    _ < b := hb r

def amount (e : Context) (w : Exposed) :=
  R ^ topCalls w.2.1 * R * fixedRun (maskedPolicy (d e) (defaults e) w.2.1)
    n 0 (initial e w.2.1) (w.1,w.2.2)

theorem point (e : Context) : (𝔼 w, amount d defaults n initial e w) < (2:ℝ)^16 := by
  let r := gather (fun _ => 0)
  rw [ex_prod]
  refine lt_of_eq_of_lt ?_ (charge_bound (fun _ => d e) (fun _ => defaults e)
    n (fun _ => initial e) r)
  apply expect_congr rfl
  intro t _
  exact integrate (fun _ => d e) (fun _ => defaults e) n (fun _ => initial e) (r,t)

theorem contextualSigner (seed : BitVec 128) :
    (𝔼 x,amount d defaults n initial (context x) (fields seed x)) < (2:ℝ)^16 := by
  rw [average seed (amount d defaults n initial)]
  exact below_all _ (fun x => point d defaults n initial (context x))

#print axioms contextualSigner
end
end Alias29.U2754.Images.Bank
