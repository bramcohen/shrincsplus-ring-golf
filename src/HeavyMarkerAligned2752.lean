import HeavyMarkerTracked2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

open Contacts Paths Batch MiddleBand
open _root_.Uniform2752.Heavy.Middle
open _root_.Alias29.Digest (Ticket)

namespace WordTariff.Histories
open Words
attribute [local irreducible] Finset.univ
set_option maxRecDepth 16000

namespace MarkerTerms
open Contacts.Sieve.Large Contacts.Sieve.Small FirstCover

open Target.Owners
variable {q : ℕ} {k : Fin 3} {j : ℕ} {l : Timeline} {f : Setting}

namespace Reference
variable (h : Reference q k j l f) (z : Fin 11) (p : Orders l f)

open GuardPower.Exchange
variable {A : Fin q → Tape k} {x : Core k} (H : h.OnTapes A x)
  {u : Trials (Fin q)} {p' : Rest k q} {y : History l f}
  (ha : (drawAll k _ u).1 = cores A x) (hy : (drawAll k _ u).2.1 = p'.1)
  (tr : tracks l f (word k x) (view l f k A (h.listing.names p) (h.listing.start p) p') y)
include H ha hy tr

theorem aligned :
    follows l f (word k x) (z:=z) (Meeting.blockRank z (unpack q u).2,
      Meeting.draw k (unpack q u).1 (unpack q u).2 z ∘ h.moved z p (h.same_of_core H ha)) (y z) := by
  rw [← h.view_eq z p H ha hy]
  exact tr z

theorem observed (i : Lane (l z) (f z)) :
    Observed k (unpack q u).1 (unpack q u).2 z (h.listing.names p z i)
      (word k x z) ((y z).2 i) := by
  have e := ((h.aligned z p H ha hy tr).2 i)
  exact observed_of_draw k _ _ z _ _ (h.moved z p (h.same_of_core H ha) i)
    (word_eq z ha) e.1 e.2.2

theorem accepted (v : Data) (ok : allowed (physical k q) (unpack q u).1 (unpack q u).2)
    (eq : physicalPath k (unpack q u).1 (unpack q u).2 j = l) :
    (y z).2 ∈ pool v k z (l z) (f z) (word k x z) ∧
    common (strict z) (y z).1 (word k x z) (y z).2 =
      Meeting.actual k (unpack q u).1 (unpack q u).2 z := by
  have track := h.aligned z p H ha hy tr
  have recov := recover_mask (unpack q u).1 (unpack q u).2 z (word k x) y k
    (h.moved z p (h.same_of_core H ha)) (word_eq z ha) track
  have cnt := (Meeting.counts k _ _ z j ok).2.1
  rw [eq] at cnt
  refine ⟨mem_filter.mpr ⟨?_,recov.2.trans cnt.symm⟩,recov.1⟩
  refine Fintype.mem_piFinset.mpr fun i => mem_product.mpr
    ⟨?_,mem_product.mpr ⟨mem_univ _,mem_univ _⟩⟩
  rw [← ((tr z).2 i).1]
  exact h.start_ok z p v i

end Reference

end MarkerTerms

#print axioms MarkerTerms.Reference.aligned
#print axioms MarkerTerms.Reference.observed
#print axioms MarkerTerms.Reference.accepted
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
