import Uniform2754ChainRepairPhysicalTiming
import Uniform2754ChainRepairPhysicalDepart
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}

namespace Coins.Account
open PhysicalRanks Paired Wide.Repair.Hybrid

def near (a w : Contacts.Path) (b : ℕ) :=
  (∃ t,b≤t ∧ t<b+4 ∧ Used (unitTape a) w t ()) ∨
  (∃ v : Visit,v.block=b ∧ v.now ∧ v.holds a w)

theorem absentVisit {u : Visit} (m : u.holds a w) :
    ¬near a w (u.block+4) := by
  rintro (⟨t,lo,hi,h⟩|⟨v,e,z,r⟩)
  · obtain ⟨j,sm,_,y,sz,e⟩ := Visit.stamp m
    have d : laterSite a w u.date t :=
      Or.inl ⟨by unfold Visit.date;omega,usedAlias _ _ h⟩
    have := (delay e sz sm d).1
    unfold Visit.date at this
    omega
  exact Visit.absent m r e z

theorem release {R : Run} (m : Models a w s R) (nz : R≠.dark)
    (gone : (R.atSlot 3).live≠true) : Released a w (s+R.finalBit) 2 := by
  have k : Choice.Matches a w s (.plain R) := ⟨m,trivial⟩
  obtain ⟨z,f,g,t,a⟩ := Choice.released k nz gone
  have b : (Choice.plain R).radius ≤ 2 :=
    by change (if R.wide then 2 else 1) ≤ 2;split <;> decide
  exact ⟨z,f,g,by omega,by omega⟩

theorem absentRun {R : Run} (m : Models a w s R) (nz : R≠.dark)
    (gone : (R.atSlot 3).live≠true) : ¬near a w (s+4) := by
  have rel := release m nz gone
  have span := (Run.span m.1 nz).2.2
  rintro (⟨t,lo,hi,h⟩|⟨v,e,z,r⟩)
  · have u : Reentry.Demand a w t := Or.inl h
    rw [show t=s+R.finalBit+(t-(s+R.finalBit)) by omega] at u
    have := (ageNarrow rel le_rfl u).1
    omega
  obtain ⟨j,sm,eq,u,b,mark⟩ := Visit.stamp r
  have p := (Reentry.Partial.limits (i:=v.date) (j:=j) (x:=u) (rev:= !w.dir v.date)
    (by unfold Visit.date;omega) rel mark).2.1 le_rfl
  unfold Visit.date at p
  unfold Visit.now at z
  omega

#print axioms absentRun
#print axioms absentVisit
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

