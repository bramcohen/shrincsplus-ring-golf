import Uniform2752LargeSweepGate
import Uniform2752LargeSweepEncoding
import Uniform2752LargeSweepCrossing

set_option autoImplicit false
set_option maxRecDepth 12000
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.SweepMatrix
open Finset Contacts Paths Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section

theorem accepted {q : ℕ} (k : Fin 3) (a : Bucket q) (r : Ticket)
    {e : ℕ} (he : e ∈ MiddleBand.endpoints true true)
    (peak : MiddleBand.atPeak k true true e a r) :
    accepts (preceding e) e (decide (e = 1)) (encode k a r).2 := by
  obtain ⟨allowed,hi,lo⟩ := (peak_crossing k a r he).mp peak
  obtain ⟨_,_,exactExit,late⟩ := encode_exact k a r allowed
  constructor
  · intro b
    by_cases hb : b.val < 9
    · exact (exactExit ⟨b.val,hb⟩).le.trans (hi _)
    · rw [late b (by omega)]
      exact Nat.zero_le _
  · rcases lo with one | ⟨i,gt⟩
    · exact Or.inl (decide_eq_true one)
    · exact Or.inr ⟨⟨i.val,by omega⟩,gt.trans_le (exactExit i).symm.le⟩

theorem cover_of_products {q : ℕ} (k : Fin 3) (s : Schedule) (e : ℕ)
    (f : Bucket q → Ticket → History) (E : Bucket q → Ticket → Prop)
    (ok : ∀ a r, E a r → accepts (preceding e) e (decide (e = 1)) (f a r).2)
    (cap : ∀ h : History, accepts (preceding e) e (decide (e = 1)) h.2 →
      prob q (fun a r => E a r ∧ f a r = h) ≤
        startMass k q h.1 * productMass (s.terminal e) (s.block e) h.1 h.2) :
    prob q E ≤ s.cost k q e := by
  apply cover_of_fibers k s e f E
  intro h
  rw [Schedule.price,trace_gate]
  split
  · exact cap h (by assumption)
  · rename_i bad
    have empty : ∀ a r, ¬ (E a r ∧ f a r = h) := by
      rintro a r ⟨ha,rfl⟩
      exact bad (ok a r ha)
    simp [prob,avg,Masks.ind,empty]

#print axioms accepted
#print axioms cover_of_products
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.SweepMatrix
