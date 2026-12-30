import HeavyColumnCount2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

open Contacts Paths Batch MiddleBand
open _root_.Uniform2752.Heavy.Middle
open _root_.Alias29.Digest (Ticket)

namespace WordTariff
open GuardPower.Exchange
attribute [local irreducible] Finset.univ
set_option maxRecDepth 18000

def preGuard (v : Data) (k : Fin 3) (q j : ℕ) (f : Timeline) :=
  let p := rates (exactData v) k j
  let x := fun z => localRates p j z (f z)
  ((List.ofFn x).foldl scalar (initial k q (f 0).fromState,0)).2

theorem pre_nn (v : Data) (k : Fin 3) (q j : ℕ) (f : Timeline) :
    0 ≤ preGuard v k q j f := by
  have go (ls : List Amount) (h : ∀ a ∈ ls, 0 ≤ a) (u : Amount) (hu : 0 ≤ u) :
      0 ≤ ls.foldl scalar u := by
    induction ls generalizing u with
    | nil => exact hu
    | cons x xs ih =>
      exact ih (fun a ha => h a (List.mem_cons_of_mem _ ha)) _ (scalar_nn hu (h x (by simp)))
  let p := rates (exactData v) k j
  let ls := List.ofFn fun z => localRates p j z (f z)
  have hn : ∀ a ∈ ls, 0 ≤ a := by
    intro a ha
    obtain ⟨z,rfl⟩ := List.mem_ofFn.mp ha
    exact local_nn ..
  exact (go ls hn (initial k q (f 0).fromState,0) ⟨(start_nn k q).1 _,le_rfl⟩).2

theorem attached_eq {q : ℕ} (v : Data) (R : Bool → ℕ) (k : Fin 3) (j : ℕ)
    (a : Bucket q) (r : Ticket) :
    let f := physicalPath k a r j
    scalarPrice k a r j (rates (exactData (GuardPower.attach v R)) k j) =
      preGuard v k q j f * GuardPower.clip (endCount f) (R (endFlag f)) := rfl

#print axioms pre_nn
#print axioms attached_eq
end WordTariff
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
