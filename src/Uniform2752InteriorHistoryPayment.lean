import Uniform2752InteriorHistoryTrace
import Uniform2752InteriorBandProgramSound

/-! The trace-fiber obligation of InteriorHistory2752 and its connection
to the marked payment used by BandProof. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Finset Bands
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open Short2755.Primary.RootGame.Alias29.Reentry
open Contacts Paths Batch

variable {k : Fin 3} {q : ℕ} (F : Family k q) (c : Case) (g : Program State)

def price (x : Desc k q) : ℚ := avg (fun a => avg (F.mass x a))

def fee (x : Desc k q) : ℚ := price F x * ((16 * 2^k.val : ℚ)^q * 2^200)

def FullPayment : Prop :=
  ∀ u : Program.Trace State 11,
    (∑ x ∈ F.toPaths.members selected c with trace c x = u, fee F x) ≤ g.product u

theorem marked_payment (hm : g.mark = mark) (full : FullPayment F c g)
    (u : Program.Trace State 11) :
    (∑ x ∈ F.toPaths.members selected c with trace c x = u, fee F x) ≤ g.charge u := by
  exact g.trace_pay (F.toPaths.members selected c) descKey selected k q c (by decide)
    (trace c) (fee F) exits9 (fun _ hx => (mem_filter.mp hx).2)
    (fun _ _ => rfl) (fun x _ => trace_marks g hm x c) full u

#print axioms marked_payment
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
