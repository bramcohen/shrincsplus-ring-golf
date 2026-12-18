import Uniform2754HighSourceOrbitUseOrder
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
open Finset Contacts Batch Rolling
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option linter.constructorNameAsVariable false

abbrev Action := Σ p : Census,Σ w : Rolling.Block,List (Pool p) × Finset (Fin w.departures)
def oneAction (S : Rolling.Step) (x : EdgeTag S) : Action :=
  let w := (S.menu x.1.val).get x.2.1
  let r := x.2.2
  ⟨x.1.val,w,useOrder w x.1.val r,r.2.2.2.2.2.2.2.val⟩
def permitted (S : Rolling.Step) (a : Action) :=
  a.1∈S.source ∧ a.2.1∈S.menu a.1 ∧ a.2.2.1.Nodup ∧
  a.2.2.2.card=a.2.2.1.length-a.2.1.returns
theorem encodeOne (S : Rolling.Step) (a : Action) (h : permitted S a) :
    ∃ x : EdgeTag S,oneAction S x=a := by
  rcases a with ⟨p,w,xs,D⟩
  obtain ⟨m,t,n,l⟩ := h
  change w∈S.menu p at t
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp t
  obtain ⟨q,u,v⟩ := selectRoles ((S.menu p).get i) p xs n D l
  refine ⟨⟨⟨p,m⟩,i,q⟩,?_⟩
  dsimp only [oneAction]
  rw [u,v]

def itinerary : (L : List Rolling.Step) → Trail L → List Action
  | [],_ => []
  | S::L,x => oneAction S x.1 :: itinerary L x.2
theorem encodeList {L : List Rolling.Step} {as : List Action}
    (h : List.Forall₂ permitted L as) : ∃ x : Trail L,itinerary L x=as := by
  induction h with
  | nil => exact ⟨(),rfl⟩
  | cons h _ ih =>
    obtain ⟨u,rfl⟩ := encodeOne _ _ h
    obtain ⟨t,rfl⟩ := ih
    exact ⟨(u,t),rfl⟩
#print axioms encodeOne
#print axioms encodeList
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
