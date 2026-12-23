import Uniform2754IncompleteD1StripeScale

namespace Uniform2754.D1.Fresh
open Finset
open Uniform2754.SideEval.Wide (digit)
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 4096

open Uniform2754.SideEval.Wide (Below)

/-- Columns within a row are counts. Copies can hold different masks or loads. -/
def slotScale (w t n busy x : ℕ) :=
  stripeScale w t n (fun c => c-busy) x

theorem slotRead {w t b x : ℕ} (ht : 0 < t) (small : t ≤ 32)
    (pad : b+5 ≤ w) (src : Below w (2^b) x) (n busy : ℕ) :
    Below w (2^(b+5)) (slotScale w t n busy x) ∧
    ∀ i, digit w i (slotScale w t n busy x) =
      if i < n*t then (i%t-busy) * digit w i x else 0 :=
  stripeRead ht pad src n _ (fun i hi => by omega)

def pairScale (w t n busy x : ℕ) :=
  slotScale w t n (busy+1) (slotScale w t n busy x)

theorem pairRead {w t b x : ℕ} (ht : 0 < t) (small : t ≤ 32)
    (pad : b+10 ≤ w) (src : Below w (2^b) x) (n busy : ℕ) :
    Below w (2^(b+10)) (pairScale w t n busy x) ∧
    ∀ i, digit w i (pairScale w t n busy x) =
      if i < n*t then (i%t-busy).descFactorial 2 * digit w i x else 0 := by
  have a := slotRead ht small (by omega) src n busy
  have z := slotRead ht small pad a.1 n (busy+1)
  refine ⟨z.1,?_⟩
  intro i
  rw [pairScale,z.2,a.2]
  split
  · rw [Nat.descFactorial_succ,Nat.descFactorial_one,Nat.sub_sub,mul_assoc]
  rfl

#print axioms pairRead
end Uniform2754.D1.Fresh
