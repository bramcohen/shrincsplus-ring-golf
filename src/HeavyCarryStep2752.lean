import HeavyCarryEnd2752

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

namespace Paid
open GuardPower.Exchange PhysicalRanks Target.Owners
variable {q : ℕ} (k : Fin 3) (j : ℕ)

namespace Carry
open _root_.Uniform2752.Spill (hits)

variable {l : Timeline} {f : Setting} (h : Reference q k j l f) (p : Orders l f)
  (z : Fin 11)
variable (x : Core k) (S : Finset (Fin q)) (y : History l f)

structure Trace : Prop where
  start : Meeting.initial k h.a h.r 0 = S
  step : ∀ z w : Fin 11, w.val = z.val+1 → ∀ i, i ∈ Meeting.initial k h.a h.r w ↔
    ∃ u, h.listing.names p z u = i ∧ survives z (Reference.word k x z) y u

variable {N : Fin 5} {s : Source q} {d : Fin N.val → ↥shifts}
  {u : Index k l N q} {v : Data} {t : Trials (Fin q)}

theorem start_eq (H : Refers k j l N x f u h)
    (hs : u.1 ∈ Fintype.piFinset (supportSet k x S)) :
    Meeting.initial k h.a h.r 0 = S := by
  ext i
  have hi := (mem_filter.mp (Fintype.mem_piFinset.mp hs i)).2
  have ht : Event.owner k h.r = x.1 := congrArg Prod.fst (show h.OnTapes u.1 x from H).target
  have ha : Event.owner k (h.a i) = (u.1 i).1.1 := congrArg Prod.fst ((show h.OnTapes u.1 x from H).helper i)
  rw [← hi,← ha,← ht]
  simp only [Meeting.initial,hits,visit,mem_filter,mem_univ,true_and,
    Fin.ext_iff] <;> rfl

theorem trace (H : Refers k j l N x f u h)
    (hs : u.1 ∈ Fintype.piFinset (supportSet k x S))
    (ok : Realized k j s l N d x f v u h p y t) :
    Trace k j h p x S y := by
  refine ⟨start_eq k j h x S H hs,?_⟩
  intro z w hw i
  obtain ⟨rest,hr⟩ := ok.residual
  have same := h.same_of_core H (mem_filter.mp hr).2.1
  rw [next_iff k j h p z w hw i]
  refine exists_congr fun a => and_congr_right fun _ => ?_
  exact (h.site same (4*z.val+4) (by omega) _).trans
    (endpoint k _ _ z _ _ _ (ok.observed z a))
end Carry

end Paid

end MarkerTerms

#print axioms MarkerTerms.Paid.Carry.start_eq
#print axioms MarkerTerms.Paid.Carry.trace
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
