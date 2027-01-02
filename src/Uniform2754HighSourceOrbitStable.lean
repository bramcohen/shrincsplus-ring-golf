import Uniform2754HighSourceOrbitEscape
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 18000
section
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

variable (k : Fin 3) (i : ℕ) (y x : Ticket) {n j z : ℕ} (b : Bits n)

theorem beforeSibling {t : ℕ} (early : t<8) (le : t < z) :
    Sibling (Event.path k (Wide.replace x z b)) t=Sibling (Event.path k x) t := by
  rw [Sibling,Sibling,Wide.start k x z b le.le (by omega)]
  exact congrArg (fun q => step _ (!q)) (Wide.before x z b le (by omega))

theorem preserve (early : i<8) (l : 1≤j) (hi : j≤8) (stop : j ≤ z)
    (p : leave ((Event.path k x).site j) ((Event.path k y).site j)) :
    let a := Wide.replace x z b
    (signature k i y a=signature k i y x) ∧ ¬survivor k y a ∧
      (quiet k i y a ↔ quiet k i y x) ∧ (internal k y a ↔ internal k y x) := by
  let a := Wide.replace x z b
  have g : leave ((Event.path k a).site j) ((Event.path k y).site j) := by
    unfold a
    rw [Wide.start k x z b stop (by omega)]
    exact p
  have visit (t : ℕ) (h : t<8) :
      (Event.path k a).site (t+1)=Sibling (Event.path k y) t ↔
      (Event.path k x).site (t+1)=Sibling (Event.path k y) t := by
    by_cases m : t<j
    · unfold a
      rw [Wide.start k x z b (by omega : t+1≤z) (by omega)]
    simp [neverVisit p l (by omega : j≤t) h,neverVisit g l (by omega : j≤t) h]
  have eq : signature k i y a=signature k i y x := by
    funext t
    have u : t.val<8 := by omega
    unfold signature PriorMask.signature
    by_cases m : t.val<j
    · have s := beforeSibling k x (z:=z) b u (by omega : t.val < z)
      have d : Event.digits a=Event.digits x := by unfold Event.digits a;rw [Wide.ranks]
      have v : (Event.path k a).site (t.val+1)=(Event.path k x).site (t.val+1) :=
        Wide.start _ _ _ _ (by omega) (by omega)
      change Sibling (Event.path k a) _=_ at s
      split
      next e => simp only [Prod.mk.injEq,decide_eq_decide];simpa [←e,send,v,s,d]
      simp only [Prod.mk.injEq,decide_eq_decide];simp [childHit,send,v,s,d]
    obtain ⟨f,r,o⟩ := escape p l (by omega : j≤t.val) u
    obtain ⟨f',r',o'⟩ := escape g l (by omega : j≤t.val) u
    split
    next e => rw [←e];simp [send,f,r,f',r']
    simp [childHit,send,f,r,o,f',r',o']
  have own : Event.owner k a=Event.owner k x := by
    apply Fin.ext
    change a.1.1.val%Event.width k=x.1.1.val%Event.width k
    unfold a
    rw [Wide.owner]
  have f : ¬survivor k y a := (departed g hi (by omega)).2
  have r : ¬survivor k y x := (departed p hi (by omega)).2
  refine ⟨eq,f,?_,?_⟩
  · change quiet k i y a ↔ _
    unfold quiet
    rw [eq,own]
    unfold survivor at f r
    exact and_congr Iff.rfl (and_congr (iff_of_true f r) Iff.rfl)
  change internal k y a ↔ _
  unfold internal
  rw [own]
  exact or_congr Iff.rfl (exists_congr fun t => and_congr_right (visit t))
#print axioms preserve
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
