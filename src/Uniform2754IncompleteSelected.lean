import Uniform2754IncompleteStopGeometry

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Stopped
open Contacts Batch Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000

variable {k : Fin 3} {n i : ℕ} {x : Ticket} {b : Bucket n}

abbrev Action (n : ℕ) := (Fin n × Bool) ⊕ (Bool → Fin n)

def wins (k : Fin 3) (x : Ticket) (b : Bucket n) (j : ℕ) (a : Fin n × Bool) :=
  if a.2 then (Event.path k (b a.1)).site (j+1) = Sibling (Event.path k x) j
  else Sibling (Event.path k (b a.1)) j = Sibling (Event.path k x) j ∧
    Event.digits x j ≤ Event.digits (b a.1) j

theorem hasWinner {j : ℕ} (d : Direct (Event.tapes k b) (Event.path k x)
    (Event.digits ∘ b) (Event.digits x) j) : ∃ a, wins k x b j a := by
  rcases d with ⟨a,h⟩ | ⟨a,h,r⟩
  · exact ⟨(a,true),h⟩
  exact ⟨(a,false),h,r⟩

def logged (p : Fin i → Action n) (a : Fin n) : ℕ → Prop
  | 0 => False
  | t+1 => (∃ (u : Fin i) (c : Bool), u.val = t ∧ p u = .inl (a,c)) ∨
    ∃ (u : Fin i) (f : Bool → Fin n) (c : Bool), u.val+1 = t ∧ p u = .inr f ∧ f c = a

def observed (C L : ℕ → Prop) : ℕ → Prop
  | 0 => True
  | t+1 => (observed C L t ∧ C t) ∨ L (t+1)

def centered (k : Fin 3) (x : Ticket) (b : Bucket n) (a : Fin n) (t : ℕ) :=
  (Event.path k (b a)).site t = (Event.path k x).site t

theorem continueOrdinary {a : Fin n} {j : ℕ} (h : centered k x b a j) :
    ordinary (Event.path k (b a)) (Event.path k x) j := by
  unfold centered at h
  unfold ordinary Sibling
  rw [Path.follows,Path.follows,h]
  cases (Event.path k (b a)).dir j <;> cases (Event.path k x).dir j <;> simp

def innerOf (hn : 0 < n) (i : ℕ) (r : Fin n → ℕ) (d : Fin n → ℤ) : Fin n :=
  if h : ∃ a, r a = i+1 ∧ d a = 1 then h.choose else ⟨0,hn⟩

theorem innerOfEq {r : Fin n → ℕ} {d : Fin n → ℤ} {a u : Fin n}
    (hn : 0 < n) (unique : ∀ z, r z = i+1 → d z = 1 → z = u)
    (endAt : r a = i+1) (hit : d a = 1) : a = innerOf hn i r d := by
  have h : ∃ z, r z = i+1 ∧ d z = 1 := ⟨a,endAt,hit⟩
  rw [innerOf,dif_pos h]
  exact (unique a endAt hit).trans (unique _ h.choose_spec.1 h.choose_spec.2).symm

#print axioms hasWinner
#print axioms continueOrdinary
#print axioms innerOfEq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Stopped
