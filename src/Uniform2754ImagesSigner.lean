import Uniform2754ImagesComplete
import Uniform2754ImagesOwner
import Uniform2754CallsMaskedSigner
namespace Alias29.U2754.Images
open Uniform2754.Calls Uniform2754.Calls.Fixed ShrincsGolf
open Uniform2754.Calls.Hypertree (Policy Path TopTable State topCalls)
open Finset BigOperators ShrincsGolfCandidate.Match
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 35000
variable {H : Type} (d : RawTable → Policy H owner) (defaults : RawTable → Path)
    (n : ℕ) (initial : RawTable → TopTable → State H)

def charge (r : RawTable) (t : Uniform2754.Calls.Wire.Table) : ℝ :=
  𝔼 o, R ^ topCalls o * R * (𝔼 f,
    fixedRun (maskedPolicy (d r) (defaults r) o) n 0 (initial r o) (t,f))

theorem charge_bound (r : RawTable) :
    (𝔼 t, charge d defaults n initial r t) < (2:ℝ)^16 := by
  unfold charge
  rw [expect_comm]
  refine lt_of_eq_of_lt ?_ (maskedSigner (d r) (defaults r) n (initial r))
  apply expect_congr rfl
  intro o _
  rw [ex_prod,mul_expect]

private theorem below_all {A : Type} [Fintype A] [Nonempty A] (f : A → ℝ)
    {b : ℝ} (hb : ∀ x, f x < b) : (𝔼 x, f x) < b := by
  obtain ⟨r,_,h⟩ := exists_max_image univ f univ_nonempty
  calc
    _ ≤ 𝔼 _ : A, f r := ex_le_ex (fun y => h y (mem_univ y))
    _ = f r := by rw [Fintype.expect_const]
    _ < b := hb r

theorem signer_law (seed : BitVec 128) (D : Finset Query)
    (cover : ∀ a, request seed a ∈ D) (reads : ∀ k : Used, physicalQuery k.val ∈ D) :
    (𝔼 x, charge d defaults n initial
      (gather (x.1 ∘ select seed D cover)) (complete D reads x)) < (2:ℝ)^16 := by
  have : Nonempty RawTable := ⟨gather (fun _ => 0)⟩
  refine lt_of_eq_of_lt (full_law seed D cover reads
    (fun y => charge d defaults n initial y.1 y.2)) ?_
  rw [ex_prod]
  exact below_all (fun r => 𝔼 t, charge d defaults n initial r t)
    (charge_bound d defaults n initial)

#print axioms signer_law
end
end Alias29.U2754.Images
