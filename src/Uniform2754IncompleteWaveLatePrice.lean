import Uniform2754IncompleteWaveTrueBand
import Uniform2754IncompleteWaveAnchor
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace EarlyCut
open Terminal
namespace Leg
variable {l : Leg n} {k : Fin 3} {B : ℕ} {r : Ticket} {b : Bucket n}
variable {j : Fin n} {bs : List Bool}

def sees (l : Leg n) (k : Fin 3) (B : ℕ) (bs : List Bool) (j : Fin n)
    (r x : Ticket) :=
  ∃ b, l.Physical k r b B ∧ bs = readBits r B (46-B) ∧ b j = x

theorem latePrice (stop : B ≤ 32) (phy : l.Physical k r b B)
    (used : j ∈ l.z.names) (late : j ∈ l.late) (gone : j ∉ l.c.Z) :
    Anchored k B 4 (l.sees k B bs j) (l.point B j) := by
  obtain ⟨t,X,sel⟩ := Slip.selected used
  have time := timing phy.valid sel
  rw [if_pos late] at time
  have rate := sel.fits _ (l.u.rated phy.valid.choice)
  rw [chargePick used sel,show (j ∈ l.c.Z) = False from eq_false gone]
  cases t with
  | central i inner date => simp [Test.delay,Test.isEarly] at time
  | band i inner d wt m =>
    obtain ⟨⟨lo,hi,_⟩,low,p,le,rfl⟩ := rate
    have top : d ≤ 8 := le.trans (lastLe ..)
    have lags : 4 < i+d := by
      simp only [Test.delay,Test.isEarly,bandWeight,decide_eq_true_eq] at time
      split at time <;> omega
    refine ⟨TrueBand k B bs (B+i-1) inner d,?_,?_⟩
    · simpa [Test.point,bandWeight] using trueBandMass (k:=k) (bs:=bs) (d:=d)
        (inner:=inner) (by omega : B ≤ B+i-1) (by omega)
    rintro s _ ⟨c,h,eq,rfl⟩
    have hit := sel.fits _ h.matched.1
    obtain ⟨u,_,x,site,tierEq,_⟩ := hit.2 j sel.mem
    obtain ⟨z,hz,g⟩ := gridMem (depthTime inner (B+i))
      (show present (Partial.frame (Event.path k s) (B+i-1)) (Event.tapes k c)
        (B+i) inner (depthAt inner (B+i)) u x j from site) low top tierEq
    have small : u = d-1 ∨ u = d := by
      have q := congrArg Prod.fst g
      unfold gridSite at q
      split at q <;> dsimp only at q <;> omega
    have a := markerAt lo site
    have land := markLanding (B:=B) (by omega) (by omega) a
    refine ⟨snapshotRole k B (B+i-1+1-B+u) s (c j),⟨z,hz,?_⟩,?_,rfl,land.2.1,fun _ => land.2.2⟩
    · dsimp only
      rw [g]
      exact ⟨s,c j,eq,a,by simp,rfl⟩
    simp only [snapshotRole]
    omega

#print axioms latePrice
end Leg
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
