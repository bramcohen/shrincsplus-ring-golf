import Uniform2754HighSourceOrbitContactBook
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
open Finset Contacts Batch Twin
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 19000
set_option linter.constructorNameAsVariable false
variable {n : ℕ} (k : Fin 3) (i : ℕ) (y : Ticket) (hn : 3≤n) (hi : i<44)
    {J : Type} (W : J → LateBook k i y n) (early : i<8)
    {lag : ℕ} {s : Shape} (o : Owners (base s k y i) lag) (x : Bucket 3)

def observeOnly : Owners (base s k y i) lag :=
    {o with future := fun r => r=(fun j => shown k (o.plans j) (x j))}

theorem actualOnly (g : Fin 6) (r : Fin 3 → Option Trace) (p : (observeOnly k i y o x).test g r) :
    r=(fun j => shown k (o.plans (order g j)) (x (order g j))) := by
  change r ∘ (shuffle g).symm = (fun j => shown k (o.plans j) (x j)) at p
  funext j
  have u := congrFun p (shuffle g j)
  rw [Function.comp_apply,Equiv.symm_apply_apply] at u
  exact u

include early in
theorem actualWitness
    (assign : ∀ x s b v z,0 < detached k i hn hi y s (fixedCut k i hi y s) x b v z →
      ∃ (j : J) (a d : ℕ),a+d≤(W j).u.total ∧ (W j).u.lag≤3 ∧
      ∀ o : Owners (base s k y i) (W j).u.lag,
        contacts o x → eachVisit s k y i x (W j).u.lag o →
        ∀ g,sortedBy o.labels g →
        let C := (W j).C a d s (layout o.labels)
        ∃ l : Fin C.count,
        1 ≤ signedRoutes k i y hi (W j) x v z a d s (layout o.labels) g l (orbitLeftover b) ∧
        C.L l=o.plans ∘ order g ∧
        C.A l (fun m => shown k (o.plans (order g m)) (x (order g m)))) :
    witness k i y hn hi W := by
  intro x s b v z h
  obtain ⟨j,a,d,r,l,p⟩ := assign x s b v z h
  obtain ⟨o,c,g⟩ := detachedHistory k i y hn hi early s x b v z h _ l
  refine ⟨j,a,d,r,observeOnly k i y o x,⟨c.1,rfl⟩,?_⟩
  intro t ht
  obtain ⟨u,e,q,w⟩ := p o c g t ht
  refine ⟨u,e,(W j).init _ _ _ _,q,?_⟩
  intro z hz
  rw [actualOnly k i y o x t z hz]
  exact w
#print axioms actualWitness
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
