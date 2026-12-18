import Uniform2754ChainRepairPhysicalRepeat
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.Repair.Hybrid
open Contacts Cover PhysicalRanks Finset Paired Paths _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000
variable {H : Type} [DecidableEq H] {V A : Finset H} {t : H → Ticket}
variable {s q z : ℕ} {w : Contacts.Path}
variable {d : Fin 4} {j r g : ℕ} {a : H → Contacts.Path}
namespace Visit
variable {u v : Visit} {x : Contacts.Path}

def now (u : Visit) := u.slot.val+1+u.grade+1≤4 ∨ u.grade=0

theorem stamp (m : u.holds x w) :
    ∃ j≤8,(j=u.grade ∨ 0<u.grade ∧ j=u.grade+1) ∧
      ∃ y,y<size j ∧ markAt x w u.date j y := by
  have b := u.small
  have q {j : ℕ} (e : inGroup x w u.date 8 j (width u.grade)) :
      ∃ y,y<size j ∧ markAt x w u.date j y := by
    obtain ⟨y,l,r,z⟩ := inGroup.hit e
    have p := size_pos j
    exact ⟨y,by omega,l,by omega,z⟩
  rcases m with e|⟨pos,e⟩
  · exact ⟨u.grade,by omega,Or.inl rfl,q e⟩
  exact ⟨u.grade+1,by omega,Or.inr ⟨pos,rfl⟩,q e⟩

theorem silent (m : u.holds x w) : Models x w (u.block+4) .dark := by
  obtain ⟨j,sm,_,y,sz,t⟩ := stamp m
  refine ⟨trivial,?_⟩
  intro i hi
  exact afterSilent t sm sz (by unfold date;omega : u.date < u.block+4+i)
    (by unfold date;omega)

theorem delayed (a : u.holds x w) (b : v.holds x w) (ord : u.date < v.date) :
    u.date+10≤v.date+v.grade+2 := by
  obtain ⟨j,sm,_,y,sz,t⟩ := stamp a
  obtain ⟨l,_,r,z,s,e⟩ := stamp b
  have p : laterSite x w u.date (v.date+1+l) := Or.inr (Or.inl ⟨v.date,l,z,ord,rfl,s,e⟩)
  have h := (delay t sz sm p).1
  omega

theorem absent (a : u.holds x w) (b : v.holds x w) (next : v.block=u.block+4) :
    ¬v.now := by
  have ord : u.date < v.date := by unfold date;omega
  have h := delayed a b ord
  unfold date at h
  unfold now
  omega

theorem longGap (m : u.block+16 ≤ v.block ∨ u.block+12=v.block ∧ ¬v.now) :
    u.date+12 ≤ v.date+v.grade := by
  unfold date
  unfold now at m
  omega

#print axioms silent
#print axioms absent
#print axioms longGap
end Visit
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.Repair.Hybrid

