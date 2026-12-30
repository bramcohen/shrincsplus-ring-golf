import HeavyOwnerPath2752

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

namespace Target.Owners
open GuardPower.Exchange PhysicalRanks
variable {q : ℕ} (k : Fin 3)

variable (s : Source q) (j e : ℕ) (b : Bool) (l : Timeline)
  (n : Fin 5) (d : Fin n.val → ↥shifts) (x : Core k)

def billAt := due k (trial s k j e b l) (endCount l) n d x

theorem support (a : Fin q → Tape k) (pos : 0 < billAt k s j e b l n d x a) :
    (inside k x a).card = (l 0).fromState.1.val ∧ (l 0).fromState.2 = 0 := by
  by_contra bad
  refine pos.not_ge (sum_nonpos fun g _ => ?_)
  unfold avg
  refine div_nonpos_of_nonpos_of_nonneg (sum_nonpos fun p _ => ?_) (by positivity)
  by_contra! h
  unfold readAt at h
  obtain ⟨v,hv,eq⟩ := realizes _ _ _ _ _ _ _ _ h
  obtain ⟨_,ok,route⟩ := active_trial s k j e b l (v:=v) (eq.symm ▸ h)
  have cnt := inside_count k x a v (mem_filter.mp hv).2.1
  apply bad
  rw [← route,cnt]
  exact ⟨(Nat.mod_eq_of_lt (number_bound k _ _ ok 0 (by decide))).symm,rfl⟩

theorem outside (a : Fin q → Tape k)
    (ne : (inside k x a).card ≠ (l 0).fromState.1.val ∨ (l 0).fromState.2 ≠ 0) :
    billAt k s j e b l n d x a = 0 := by
  refine le_antisymm (le_of_not_gt fun h => ?_) ?_
  · have t := support k s j e b l n d x a h
    exact ne.elim (fun f => f t.1) (fun f => f t.2)
  apply sum_nonneg
  intro g _
  unfold avg
  exact div_nonneg (sum_nonneg fun p _ => envelope_nn _ _ _ _ _ _ _ _) (by positivity)

end Target.Owners

#print axioms Target.Owners.support
#print axioms Target.Owners.outside
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
