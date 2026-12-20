import Uniform2754LatePrefixFrame
import Uniform2754LatePrefixIntegral

/-! Induction on the number of dates remaining. Only completions
with a positive tariff need a witness for the next step. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


namespace Prefix
namespace Frame
variable {price : Price} {a h m : ℕ}

def allowance (u : Frame n j) (f : State → ℚ) := weight u.P u.H * (u.factor * f u.state)

structure Proof (k : Fin 3) (price : Price) (a h m : ℕ) (q : Tariff n j) where
  valid : ℕ → Frame n j → Prop
  nn : ∀ b x y, 0 ≤ q b x y
  start : ∀ o S, valid 0 (first k o S)
  done : ∀ u, valid (j+1) u → ∀ x y, u.P x → history u.H y →
    q u.prefixTrace x y ≤ u.factor * terminal ⟨Event.width k,n,j⟩ a h m u.state
  next : ∀ t ≤ j, ∀ u, valid t u → ∃ l : List (Frame n j),
    (∀ v ∈ l, valid (t+1) v) ∧
    (∀ x y b, 0 < q b x y → holds t u x y b → ∃ v ∈ l, holds (t+1) v x y b) ∧
    ∀ f : State → ℚ, (∀ z, 0 ≤ f z) →
      (l.map fun v => allowance v f).sum ≤
        allowance u (step price ⟨Event.width k,n,j⟩ t f)

variable {q : Tariff n j}

def Proof.law (p : Proof k price a h m q) :
    RouteLaw price ⟨Event.width k,n,j⟩ a h m (Node n) Node.charge Node.cap where
  valid t v := ∃ u, p.valid t u ∧ node q t u = v
  finish := by
    rintro _ ⟨u,h,rfl⟩
    exact finish q u _ (p.done u h)
  split := by
    rintro t ht _ ⟨u,h,rfl⟩
    obtain ⟨l,ok,hit,cost⟩ := p.next t ht u h
    refine ⟨l.map (node q (t+1)),?_,cover q t u l p.nn hit,?_⟩
    · intro v hv
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hv
      exact ⟨w,ok w hw,rfl⟩
    · intro f nn
      rw [List.map_map]
      exact cost f nn

theorem Proof.bound (p : Proof k price a h m q) :
    avg (fun x => avg (fun y => ∑ b, q b x y)) ≤
      (numerator price ⟨Event.width k,n,j⟩ a h m : ℚ) / 2^256 := by
  apply RouteLaw.integral k j p.law
  exact fun o S => ⟨first k o S,p.start o S,first_node q k o S⟩

#print axioms Proof.bound
end Frame
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
