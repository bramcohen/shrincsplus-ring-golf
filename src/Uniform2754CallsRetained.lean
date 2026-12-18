import Uniform2754CallsRenew
namespace Uniform2754.Calls.Fixed
open Alias29.U2754.Digest (Answer Place)
open Digest (Failure Stage width)
open Hypertree (Path VisitData Program)
open Retry (Attempt)
noncomputable section
open scoped Classical
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 20480

def samePrefix (k : Stage) (x y : Path) : Prop :=
  x.1 = y.1 ∧ ((k = .second ∨ k = .third) → x.2.1 = y.2.1) ∧
    (k = .third → x.2.2 = y.2.2)

theorem sameFailure (d : Program) (x y : Path) (k : Stage)
    (p : samePrefix k x y) (h : (d.run x).retry = some k) : d.run y = d.run x := by
  rcases x with ⟨a,b,c⟩
  rcases y with ⟨a',b',c'⟩
  rcases p with ⟨e,m,t⟩
  change a = a' at e
  subst a'
  by_cases f : d.first.fail a
  · simp [Program.run,Hypertree.step,f]
  by_cases g : (d.second a).fail b
  · have z : k = .second := by
      simpa [Program.run,Program.tail,Hypertree.step,f,g] using h.symm
    have eq : b=b' := m (Or.inl z)
    subst b'
    simp [Program.run,Program.tail,Hypertree.step,f,g]
  have z : k = .third := by
    by_cases l : (d.third a b).fail c
    · simpa [Program.run,Program.tail,Program.last,Hypertree.step,f,g,l] using h.symm
    simp [Program.run,Program.tail,Program.last,Hypertree.step,Hypertree.finish,f,g,l] at h
  have eq : b=b' := m (Or.inr z)
  have eq' : c=c' := t z
  subst b' c'
  rfl

variable (addr : Layout) (fs : List Failure) (s : Place) (k : Stage) (z x : World)

theorem keepView :
    view addr fs s (mix addr (fs ++ [⟨s,k⟩]) z x).1 = view addr fs s z.1 := by
  funext i
  by_cases h : known addr fs i ∨ cell addr s i
  · have h' : known addr (fs ++ [⟨s,k⟩]) i := by
      rcases h with (u|⟨f,hf,e⟩)|e
      · exact Or.inl u
      · exact Or.inr ⟨f,List.mem_append_left _ hf,e⟩
      · exact Or.inr ⟨⟨s,k⟩,by simp,e⟩
    simp [view,h,mix,blend,h']
  simp [view,h]

theorem keepPath :
    samePrefix k (path s z.2) (path s (mix addr (fs ++ [⟨s,k⟩]) z x).2) := by
  have a : lower (fs ++ [⟨s,k⟩]) s.2 := ⟨⟨s,k⟩,by simp,rfl⟩
  refine ⟨?_,fun h => ?_,fun h => ?_⟩
  · simp [path,mix,forest,blend,a]
  · have b : middle (fs ++ [⟨s,k⟩]) s.2.2 := ⟨⟨s,k⟩,by simp,h,rfl⟩
    simp [path,mix,forest,blend,b]
  · have c : high (fs ++ [⟨s,k⟩]) s.2.2.2 := ⟨⟨s,k⟩,by simp,h,rfl⟩
    simp [path,mix,forest,blend,c]

def visit (v : VisitData (width s) (addr s)) (w : World) :=
  v.attempt false (view addr fs s w.1) (path s w.2)

theorem sameVisit (v : VisitData (width s) (addr s))
    (a : view addr fs s z.1 = view addr fs s x.1)
    (b : samePrefix k (path s z.2) (path s x.2))
    (h : (visit addr fs s v z).retry = some k) :
    visit addr fs s v x = visit addr fs s v z := by
  unfold visit VisitData.attempt at *
  rw [←a]
  simp only [VisitData.path,Bool.false_eq_true,if_false] at *
  by_cases f : v.failed false (view addr fs s z.1) = true
  · simp [Hypertree.firstStep,f]
  simp only [Hypertree.firstStep,f] at h ⊢
  rw [sameFailure _ _ _ k b h]

theorem retained (v : VisitData (width s) (addr s))
    (h : (visit addr fs s v z).retry = some k) :
    visit addr fs s v (mix addr (fs ++ [⟨s,k⟩]) z x) = visit addr fs s v z :=
  sameVisit addr fs s k _ _ v (keepView addr fs s k z x).symm (keepPath addr fs s k z x) h

theorem retainedIff (v : VisitData (width s) (addr s)) :
    (visit addr fs s v (mix addr (fs ++ [⟨s,k⟩]) z x)).retry = some k ↔
      (visit addr fs s v z).retry = some k := by
  constructor
  · intro h
    obtain ⟨a,b,c⟩ := keepPath addr fs s k z x
    have e := sameVisit addr fs s k _ z v (keepView addr fs s k z x)
      ⟨a.symm,fun r => (b r).symm,fun r => (c r).symm⟩ h
    rw [e,h]
  intro h
  rw [retained addr fs s k z x v h,h]

#print axioms retainedIff
end
end Uniform2754.Calls.Fixed
