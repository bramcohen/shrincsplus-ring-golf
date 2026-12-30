import HeavyColumnScalar2752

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

open PhysicalRanks
variable {q : ℕ}

structure Position (s : Source q) (k : Fin 3) (j e : ℕ) (b : Bool) (f : Timeline)
    (v : Data) (R : Bool → ℕ) where
  G : Costs k (Fin q) (endCount f)
  stable : ∀ (n : Fin 5) (d : Fin n.val → ↥shifts), ∀ i ∈ canonical (L:=Fin q) (endCount f) n.val,
    blind k (names i) (G n d i)
  pos : ∀ (n : Fin 5) (d : Fin n.val → ↥shifts), ∀ i ∈ canonical (L:=Fin q) (endCount f) n.val,
    ∀ a, 0 ≤ observed k (G n d i) a
  pays : ∀ (n : Fin 5) (d : Fin n.val → ↥shifts), ∀ i ∈ canonical (L:=Fin q) (endCount f) n.val, ∀ a,
    0 < trial s k j e b f a → leftNames i = GuardPower.Exchange.centers k a →
    GuardPower.useful (helper k a) (target k a) (GuardPower.Exchange.extra i) d →
      trial s k j e b f a ≤ observed k (G n d i) a
  cap : ∀ (n : Fin 5) (d : Fin n.val → ↥shifts), ∑ i ∈ canonical (L:=Fin q) (endCount f) n.val, tapeAvg k (G n d i) ≤
    preGuard v k q j f * ((R (endFlag f) : ℚ)/2048)^n.val
  free : routeMass k j (s.gate j) (s.charge e j b) f ≤ preGuard v k q j f

variable (s : Source q) (k : Fin 3) (j e : ℕ) (b : Bool) (v : Data) (R : Bool → ℕ)

theorem position_route (gate : ∀ a r, s.gate j a r → Event.regular k a r)
    (a : Bucket q) (r : Ticket)
    (h : Position s k j e b (physicalPath k a r j) v R) :
    routeMass k j (s.gate j) (s.charge e j b) (physicalPath k a r j) ≤
      scalarPrice k a r j (rates (exactData (GuardPower.attach v R)) k j) := by
  let f := physicalPath k a r j
  have eq := route_eq s k j e b f gate
  rw [attached_eq,eq]
  refine clip_bound k _ _ _ _ h.G ?_ h.cap (pre_nn v k q j f) (eq.symm.le.trans h.free)
  exact fun n d => ⟨h.stable n d,h.pos n d,fun y hy _ => end_count s k j e b f y hy,h.pays n d⟩

#print axioms position_route
end WordTariff
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
