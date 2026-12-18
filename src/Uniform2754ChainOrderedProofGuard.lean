import Uniform2754ChainOrderedProofDue
import Alias29ContactsGuard
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {n j h : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}
    {xs : List (Cover.Mark (Fin n))} (v : Population k n j x)


theorem ageGuard {r : ℕ} (a : Fin n) (X : Bucket n) (bound : r ≤ 44)
    (start : ∃ d : ℤ, -4 ≤ d ∧ d ≤ 4 ∧ Geometry.same d
      (((Event.path k (X a)).site r).val-((Event.path k x).site r).val : ℤ))
    (hit : Touches ((Event.path k (X a)).site 44) ((Event.path k x).site 44))
    (ne : (Event.path k (X a)).site 44 ≠ (Event.path k x).site 44) : 7 ≤ 44-r := by
  by_contra! u
  obtain ⟨d,g,l,m⟩ := start
  have v := physicalGap (Event.tapes k X) (Event.path k x) r (44-r) a m
  rw [Nat.add_sub_of_le bound] at v
  obtain ⟨z,f,s,t,_⟩ := gapBound v g l
  have w := size_mono (show 44-r ≤ 6 by omega)
  change _ ≤ 64 at w
  have e := supportSeparated (touchSupport hit) f (by omega) (by omega)
  rw [e] at f
  apply ne
  apply Fin.ext
  change Geometry.same 0 (((Event.path k (X a)).site 44).val-((Event.path k x).site 44).val : ℤ) at f
  unfold Geometry.same at f
  omega

theorem beginsUpper (a : Fin n) : begins v a ≤ j+1 := by
  unfold begins
  split
  · exact (v.valid a ‹_›).2.1
  split <;> omega

theorem actualAge (a : Fin n) (X : Bucket n) (hx : v.H a (X a)) (hi : j ≤ 43)
    (hit : Touches ((Event.path k (X a)).site 44) ((Event.path k x).site 44))
    (ne : (Event.path k (X a)).site 44 ≠ (Event.path k x).site 44) : 7 ≤ 44-begins v a := by
  have t := beginsUpper v a
  rcases mem_union.mp (v.all a) with m|c
  · rcases mem_union.mp m with m|u
    · rw [begins,if_pos m]
      have b := v.valid a m
      apply ageGuard a X (by omega) _ hit ne
      have f := v.site a m _ hx
      simp only [releaseFrame,FrameOf.atSite,Geometry.same,Geometry.orient,size,pow_zero,one_mul] at f
      split at f
      · exact ⟨-v.d a,by omega,by omega,by unfold Geometry.same;omega⟩
      · exact ⟨v.d a,b.2.2.1,b.2.2.2,f.symm⟩
    have e := disjoint_left.mp v.disjoint u
    rw [begins,if_neg e,if_pos u]
    decide
  have e := disjoint_left.mp v.separate c
  rw [mem_union,not_or] at e
  rw [begins,if_neg e.1,if_neg e.2]
  apply ageGuard a X (by omega) _ hit ne
  exact ⟨0,by decide,by decide,by rw [v.center a c _ hx,sub_self];rfl⟩
#print axioms actualAge
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
