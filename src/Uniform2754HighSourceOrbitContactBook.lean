import Uniform2754HighSourceOrbitEstimate
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
open Finset Contacts Batch Twin
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2900000
set_option maxRecDepth 19000
set_option linter.constructorNameAsVariable false
variable {n : ℕ} (k : Fin 3) (i : ℕ) (y : Ticket) (hn : 3≤n) (hi : i<44)
    {J : Type} [Fintype J] (W : J → LateBook k i y n) (early : i<8)
include early in
theorem detachedHistory (s : Shape) (x : Bucket 3) (b : Bucket n) (v : Bool) (z : Ticket)
    (h : 0 < detached k i hn hi y s (fixedCut k i hi y s) x b v z)
    (lag : ℕ) (l : lag ≤3) :
    ∃ o : Owners (base s k y i) lag, contacts o x ∧ eachVisit s k y i x lag o := by
  let V := fun j => allContacts s k y i (x j)
  have a := (detachedWitnessed k i hn hi y s (fixedCut k i hi y s) x b v z h).1
  obtain ⟨o,c,t,q⟩ := assignVisits (by omega : i+1≤43) l V x a
    (fun j => realContacts s k y i (x j))
  refine ⟨o,⟨?_,c.2⟩,?_⟩
  · intro j d r e
    have p := c.1 j
    rw [e] at p
    exact p.2
  intro j d bound hit outside
  obtain ⟨w,m,rfl⟩ := included s k y i (x j) (realSeat j) (a j) d bound hit outside
  refine ⟨t j w m,?_⟩
  intro r hr
  obtain ⟨tr,e,p⟩ := (q r).mp hr j w m
  refine ⟨tr,e,?_⟩
  intro u hu
  rw [show u=⟨i+1+w.age,by omega⟩ from Fin.ext hu]
  exact p.trans (realContacts s k y i (x j) w m).symm

include early in
theorem bookedWitness
    (assign : ∀ x s b v z,0 < detached k i hn hi y s (fixedCut k i hi y s) x b v z →
      ∃ (j : J) (a d : ℕ),a+d≤(W j).u.total ∧ (W j).u.lag≤3 ∧
      ∀ o : Owners (base s k y i) (W j).u.lag,
        contacts o x → eachVisit s k y i x (W j).u.lag o →
        supplied o ((W j).C a d s (layout o.labels))
          (signedRoutes k i y hi (W j) x v z a d s (layout o.labels)) (orbitLeftover b) 1) :
    witness k i y hn hi W := by
  intro x s b v z h
  obtain ⟨j,a,d,r,l,p⟩ := assign x s b v z h
  obtain ⟨o,c,g⟩ := detachedHistory k i y hn hi early s x b v z h _ l
  exact ⟨j,a,d,r,o,c,p o c g⟩
#print axioms detachedHistory
#print axioms bookedWitness
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
