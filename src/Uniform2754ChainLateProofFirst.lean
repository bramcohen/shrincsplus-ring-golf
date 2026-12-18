import Uniform2754ChainLateProofEarlier
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 15000
variable {n j h : ℕ} {k : Fin 3}

def prior (k : Fin 3) (j : ℕ) (x : Ticket) (b : Bucket n) :=
  First (Event.tapes k b) (Event.path k x) (Event.digits ∘ b) (Event.digits x) j

theorem observed (b : Bucket n) : Exposed k (j+1) (fun x => prior k j x b) := by
  intro a ha w x d z
  obtain ⟨hj,notD,notI,prev⟩ := z
  have sib (t : ℕ) (ht : t ≤ j) :
      Sibling (Event.path k (Wide.replace x a d)) t = Sibling (Event.path k x) t := by
    have dir : (Event.path k (Wide.replace x a d)).dir t = (Event.path k x).dir t :=
      Wide.before x a d (by omega) (by omega)
    rw [Sibling,Sibling,dir,Wide.start k x a d (by omega : t ≤ a) (by omega)]
  have dig : Event.digits (Wide.replace x a d) = Event.digits x := by
    unfold Event.digits
    rw [Wide.ranks]
  refine ⟨hj,?_,?_,?_⟩
  · simpa only [Direct,GoodSend,dig,sib j le_rfl] using notD
  · simpa only [Immediate,sib j le_rfl] using notI
  intro t ht
  simpa only [Direct,GoodSend,Immediate,dig,sib t ht.le] using prev t ht

theorem price {I : Type} (hn : n ≤ 28) (hj : j < 46) (lo : 2 ≤ h) (hh : h ≤ 11)
    (last : j+h ≤ 46) (c : Fin 9)
    (s : Ticket → Finset I) (v : ∀ x, I → Population k n j x)
    (cover : ∀ x b, prior k j x b → ∃ a ∈ s x, history (v x a).H b)
    (M : ℕ → ℚ)
    (upper : ∀ d ≤ n, Load.unitCap k * avg (fun x => ∑ a ∈ s x, (v x a).price d) ≤ M d)
    (nn : ∀ d ≤ n, 0 ≤ M d) :
    occurrenceCost (completeClass j h hh c) k n ≤ projectedBill n j h c M :=
  invoice hn hj lo hh last c (prior k j) observed (fun _ _ e => e.1.1.2) s v cover M upper nn
#print axioms price
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
