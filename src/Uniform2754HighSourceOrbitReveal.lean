import Uniform2754HighSourceOrbitEscape
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 18000
variable (k : Fin 3) (i : ℕ) (y x : Ticket)

def internal :=
  Event.owner k x=Event.owner k y ∨
    ∃ t, t<8 ∧ (Event.path k x).site (t+1)=Sibling (Event.path k y) t

def units : ℕ := if internal k y x then 2 else 4

theorem sharedNarrow (h : internal k y x) (stop : ¬survivor k y x) :
    narrow (Event.path k x) (Event.path k y) 8 := by
  rcases h with h|⟨t,l,h⟩
  · apply ownerNarrow _ _ _ stop
    have e := congrArg Fin.val h;exact Fin.ext e
  exact directNarrow _ _ h l

theorem eligible (early : i<8) (stop : ¬survivor k y x) (busy : ¬quiet k i y x) :
    ready (Event.path k x) (Event.path k y) 8 := by
  by_contra h
  have cold : ¬internal k y x := fun e => h (narrowReady _ _ (sharedNarrow k y x e stop))
  apply busy
  refine ⟨fun e => cold (Or.inl e),stop,?_⟩
  funext t
  have ns : ¬send k y t.val x := by
    rintro (v|⟨v,_⟩)
    · exact cold (Or.inr ⟨t.val,by omega,v⟩)
    exact h (nearReady _ _ (sameSibling _ _ v) (by omega) (by omega) le_rfl stop)
  by_cases m : t.val=i
  · simp [signature,m,silent,m ▸ ns]
  have nc (c : Bool) : ¬childHit k y t.val c x := by
    rintro (v|v)
    · exact ns v
    exact h (pairReady _ _ v (by omega) stop)
  simp [signature,m,PriorMask.signature,silent,ns,nc]

#print axioms eligible
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
