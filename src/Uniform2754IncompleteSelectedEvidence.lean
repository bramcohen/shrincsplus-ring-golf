import Uniform2754IncompleteSelectedExit
import Uniform2754IncompleteSelectedWitness
import Uniform2754IncompleteStoppedWeights

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Stopped
open Contacts Batch Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000

variable {k : Fin 3} {n i : ℕ} {x : Ticket} {b : Bucket n}

variable {y : Bucket n}

/-- Conditions read from a sample before erasing redundant direct actions. -/
structure Evidence (k : Fin 3) (x : Ticket) (y : Bucket n)
    (p : Fin i → Action n) (r : Fin n → ℕ) : Prop where
  visit : ∀ t a, p t = .inl (a,true) →
    (Event.path k (y a)).site (t.val+1) = Sibling (Event.path k x) t.val
  send : ∀ t a, p t = .inl (a,false) →
    Sibling (Event.path k (y a)) t.val = Sibling (Event.path k x) t.val ∧
    Event.digits x t.val ≤ Event.digits (y a) t.val
  parents : ∀ t f, p t = .inr f → ∀ c,
    (Event.path k (y (f c))).site (t.val+1) ≠ Sibling (Event.path k x) t.val ∧
    Pair ((Event.path k (y (f c))).site (t.val+1)) (step (Sibling (Event.path k x) t.val) c)
  stays : ∀ t f, p t = .inr f → ∀ a,
    observed (centered k x y a) (logged p a) t.val ∧ centered k x y a t.val →
      centered k x y a (t.val+1)
  last : ∀ a, observed (centered k x y a) (logged p a) i ∧ centered k x y a i →
    centered k x y a (i+1) ∧ Event.digits (y a) i < Event.digits x i
  dates : ∀ a, r a ≤ i+1 ∧ observed (centered k x y a) (logged p a) (r a) ∧
    ∀ t ≤ i+1, observed (centered k x y a) (logged p a) t → t ≤ r a

theorem evidenceOfFamily (hn : 0 < n) (hi : i < 44) {z : Term k n i x}
    (hz : z ∈ family k x hn hi) (hy : history z.box y) :
    ∃ p : Fin i → Action n, Evidence k x y p z.state.r := by
  obtain ⟨b,_,rfl⟩ := mem_image.mp hz
  let P := planOf hn b.property
  have h : history P.box y := hy
  refine ⟨P.action,⟨?_,?_,fun _ _ e c => P.replayPair h e c,?_,?_,P.finalDate h⟩⟩
  · intro t a sel
    exact P.replayWin h sel
  · intro t a sel
    exact P.replayWin h sel
  · intro t f sel a live
    exact (P.staysOnMiss h t.isLt.le (P.actionPair sel).1 live).1
  intro a live
  exact P.staysOnMiss h le_rfl b.property.2.1 live

#print axioms evidenceOfFamily
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Stopped
