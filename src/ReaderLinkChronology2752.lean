import Uniform2752NonceLinkPool

/-! ReaderLinkChronology2752. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.LinkReadout
open ShrincsGolf Finset
open Uniform2754.Menu (Answer)
open Short2755.Windows (floorQ)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 10000
set_option maxRecDepth 16000

variable {N : ℕ}

structure Schedule (N : ℕ) where
  ask : Fin N → Words N → Option Query
  past : ∀ i j, i ≤ j → ∀ t a, ask i (Function.update t j a) = ask i t
  once : ∀ t i j q, ask i t = some q → ask j t = some q → i = j
  prescribed : Query → Option Answer
  next : Query → Answer → Option Query
  recover : Query → Query → Answer
  decode : ∀ q a r, next q a = some r → a = recover q r

structure Targets (rate : ℚ) where
  values : Option Query → Finset Answer
  bound : ∀ q, ((values q).card : ℚ) ≤ 2^256 * rate

theorem predictable {prior event : Words N → Prop} {rate : ℚ}
    (gate : Fin N → Words N → Prop) (target : Fin N → Words N → Finset Answer)
    (cover : ∀ t, event t → ∃ i, gate i t ∧ t i ∈ target i t)
    (once : ∀ t i j, gate i t → gate j t → i = j)
    (early : ∀ t i, gate i t → prior t)
    (past : ∀ i t a, gate i (Function.update t i a) → gate i t)
    (stable : ∀ i t a, target i (Function.update t i a) = target i t)
    (size : ∀ i t, ((target i t).card : ℚ) ≤ 2^256 * rate) :
    ReadAfter prior event rate := by
  refine ⟨gate,fun i t => gate i t ∧ t i ∈ target i t,target,cover,once,early,?_,fun i t _ => size i t⟩
  rintro i t a ⟨g,mem⟩
  rw [Function.update_self,stable] at mem
  exact ⟨past i t a g,mem⟩

theorem oneAt {prior event : Words N → Prop} (i : Fin N)
    (target : Words N → Answer)
    (early : ∀ t a, prior (Function.update t i a) → prior t)
    (stable : ∀ t a, target (Function.update t i a) = target t)
    (pay : ∀ t, event t → prior t ∧ t i = target t) :
    ReadAfter prior event (floorQ ^ 2) := by
  refine single_word prior event (fun j t => j = i ∧ prior t) (fun j t => j = i ∧ event t)
    (fun _ => target) (fun t h => ⟨i,rfl,h⟩) (fun _ _ _ g h => g.1.trans h.1.symm)
    (fun _ _ g => g.2) ?_
  rintro j t a ⟨rfl,h⟩
  obtain ⟨pre,eq⟩ := pay _ h
  rw [Function.update_self,stable] at eq
  exact ⟨⟨rfl,early t a pre⟩,eq⟩

namespace Schedule
variable (s : Schedule N) {rate : ℚ} (b : Targets rate)

def First (i : Fin N) (t : Words N) :=
  ∃ q, s.ask i t = some q ∧ s.prescribed q = some (t i)

def Link (u v : Fin N) (t : Words N) :=
  ∃ q r, s.ask u t = some q ∧ s.ask v t = some r ∧ s.next q (t u) = some r

def Terminal (i : Fin N) (t : Words N) := t i ∈ b.values (s.ask i t)

theorem firstRead (i : Fin N) : ReadAfter (fun _ => True) (s.First i) (floorQ ^ 2) := by
  apply oneAt i (fun t => ((s.ask i t).bind s.prescribed).getD 0) (fun _ _ _ => trivial)
  · intro t a
    rw [s.past i i le_rfl]
  · rintro t ⟨q,h,k⟩
    exact ⟨trivial,by rw [h,Option.bind_some,k] <;> rfl⟩

theorem linkRead {v u : Fin N} (lt : v < u) (prior : Words N → Prop)
    (early : ∀ t a, prior (Function.update t u a) → prior t) :
    ReadAfter prior (fun t => prior t ∧ s.Link u v t) (floorQ ^ 2) := by
  let target := fun t => ((s.ask u t).bind fun q => (s.ask v t).map (s.recover q)).getD 0
  apply oneAt u target early
  · intro t a
    dsimp only [target]
    rw [s.past u u le_rfl,s.past v u lt.le]
  · rintro t ⟨pre,q,r,h,k,e⟩
    refine ⟨pre,?_⟩
    dsimp only [target]
    rw [h,k]
    exact s.decode q _ r e

theorem terminalRead (v : Fin N) :
    ReadAfter (fun _ => True) (s.Terminal b v) rate := by
  refine predictable (fun i _ => i = v) (fun i t => b.values (s.ask i t))
    (fun t h => ⟨v,rfl,h⟩) (fun _ _ _ g h => g.trans h.symm)
    (fun _ _ _ => trivial) (fun _ _ _ h => h) ?_ (fun _ _ => b.bound _)
  intro i t a
  rw [s.past i i le_rfl]

theorem terminalEarlier {v u : Fin N} (lt : v < u) (t : Words N) (a : Answer) :
    s.Terminal b v (Function.update t u a) → s.Terminal b v t := by
  unfold Terminal
  rw [s.past v u lt.le,Function.update_of_ne lt.ne]
  exact id

theorem backward {v u : Fin N} (lt : v < u) :
    InOrder (fun t => s.Terminal b v t ∧ s.Link u v t) rate :=
  ⟨s.Terminal b v,.inr ⟨s.terminalRead b v,s.linkRead lt _ (s.terminalEarlier b lt)⟩⟩

#print axioms firstRead
#print axioms linkRead
#print axioms terminalRead
#print axioms terminalEarlier
#print axioms backward
end Schedule
#print axioms predictable
#print axioms oneAt
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.LinkReadout
