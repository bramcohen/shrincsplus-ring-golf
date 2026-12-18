import Alias29ContactsRepair
import Alias29ContactsKeys
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.DestinationGuard
open Finset Contacts PhysicalRanks
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 9000

variable {H : Type} (p : Tapes H) (w : Path)

/-- Four positive masks for the complete last sibling. The second disjunct
depends on the helper's first guard turn. -/
theorem lastMask (y : Site) :
    Joined p 2 44 y ↔ ∀ b c : Bool, ∃ h,
      Pair (p.pos h 44) (step y b) ∨ Pair (p.pos h 45) (step (step y b) c) := by
  rw [Contacts.Joined]
  constructor
  · intro m b c
    rcases m b with n|⟨h,e⟩
    · rw [Contacts.Joined] at n
      obtain ⟨h,q⟩ := suppliedChild p (n c)
      exact ⟨h,Or.inr q⟩
    exact ⟨h,Or.inl (by rw [←e];exact pairStep _ _)⟩
  intro m b
  by_cases v : ∃ h, Pair (p.pos h 44) (step y b)
  · obtain ⟨h,e⟩ := v
    exact joinedPair p 1 e
  left
  apply joinedTwo p
  intro c
  obtain ⟨h,e⟩ := m b c
  exact ⟨h,e.resolve_left (fun k => v ⟨h,k⟩)⟩

private theorem fixedParents (x z : Site) (u v : Bool)
    (e : step (step x u) v = step (step z u) v) : x=z := by
  have inj (p q : Site) (i : Bool) (a : step p i = step q i) : p=q := by
    apply Fin.ext
    have h := Geometry.childInjective (eqChild _ _ _ _ a)
    unfold Geometry.same at h
    omega
  exact inj _ _ u (inj _ _ v e)

def offset (b u v : Bool) : Site :=
  if b then (if u then (if v then 1535 else 1023) else (if v then 511 else 2048))
  else (if u then (if v then 1 else 1538) else (if v then 1026 else 514))

theorem atOuter (z y : Site) (b u v : Bool)
    (a : step (step z u) v = step (step (step y (!b)) (!b)) (!b)) :
    z = step y b + offset b u v := by
  apply fixedParents _ _ u v
  have e (c : Bool) : step y c = twice y + step 0 c := by
    simpa using stepAdd y 0 c
  rw [a,e,e,add_assoc,stepAdd,stepAdd,stepAdd,stepAdd]
  congr 1
  cases b <;> cases u <;> cases v <;> decide

theorem silentShift (x : Site) (b u v : Bool) :
    ¬Touches (x+offset b u v) x := by
  have e : offset b u v ≠ 0 ∧ offset b u v ∉ shifts := by
    cases b <;> cases u <;> cases v <;> decide
  intro t
  have n : x+offset b u v ≠ x := fun h => e.1 (add_left_cancel (h.trans (add_zero x).symm))
  obtain ⟨s,hs,k⟩ := mem_image.mp (loc n (touchSupport t))
  exact e.2 ((add_left_cancel k : s=offset b u v) ▸ hs)

theorem silentWitness (m : Joined p 2 44 (Sibling w 43)) :
    ∃ h u v, p.pos h 44 = w.site 44 + offset (w.dir 43) u v ∧
      ¬Touches (p.pos h 44) (w.site 44) := by
  obtain ⟨h,j⟩ := (lastMask p _).mp m (!(w.dir 43)) (!(w.dir 43))
  obtain ⟨u,v,e⟩ : ∃ u v, step (step (p.pos h 44) u) v =
      step (step (Sibling w 43) (!(w.dir 43))) (!(w.dir 43)) := by
    rcases j with (a|a)|(a|a)
    · exact ⟨false,!(w.dir 43),congrArg (fun s => step s (!(w.dir 43))) a.symm⟩
    · exact ⟨true,!(w.dir 43),congrArg (fun s => step s (!(w.dir 43))) a.symm⟩
    · exact ⟨p.dir h 44,false,by rw [←p.follows]; exact a.symm⟩
    · exact ⟨p.dir h 44,true,by rw [←p.follows]; exact a.symm⟩
  have d := atOuter (p.pos h 44) (w.site 43) (w.dir 43) u v e
  rw [←w.follows] at d
  exact ⟨h,u,v,d,by rw [d];exact silentShift _ _ _ _⟩

#print axioms lastMask
#print axioms silentWitness
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.DestinationGuard
