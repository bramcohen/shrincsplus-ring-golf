import HeavyWordStop2752
import Alias29ContactsDraw

namespace Uniform2752.Heavy.Middle
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace Meeting
open Read Words

open _root_.Short2755.Primary.RootGame.Alias29
open Contacts
open _root_.Alias29.Digest (Ticket)
set_option maxRecDepth 14000

theorem raw_spec : ∀ (a : Fin 5) (w : Word), a.val ≤ (raw a w).val ∧
    ∀ i : Fin 4, a.val ≤ i.val → i.val ≤ (raw a w).val →
      (w i = false ↔ i.val < (raw a w).val) := by
  decide +kernel

theorem exit_spec (a : Fin 5) (b v : Word) : a.val ≤ (exitAt a b v).val ∧
    ∀ i : Fin 4, a.val ≤ i.val → i.val ≤ (exitAt a b v).val →
      (v i = b i ↔ i.val < (exitAt a b v).val) := by
  have h := raw_spec a (toggle b v)
  refine ⟨h.1,fun i lo hi => ?_⟩
  exact Iff.trans (show v i = b i ↔ toggle b v i = false by
    change v i = b i ↔ xor (b i) (v i) = false
    cases b i <;> cases v i <;> decide) (h.2 i lo hi)

theorem same_exit {a : Fin 5} {b w v : Word} (h : agrees a b w v) :
    exitAt a b w = exitAt a b v := Fin.ext (stop_eq h)

#print axioms raw_spec
#print axioms exit_spec
#print axioms same_exit
end Meeting
end
end Uniform2752.Heavy.Middle
