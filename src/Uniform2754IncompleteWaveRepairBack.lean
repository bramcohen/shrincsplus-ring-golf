import Uniform2754IncompleteWaveTestBack
import Uniform2754IncompleteWaveReturnPrice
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
variable {k : Fin 3} {B : ℕ}

theorem repairBack (stop : B ≤ 32) : RepairBack k n B := by
  intro l j used late bs v
  by_cases ok : ∃ r b, l.Physical k r b B
  · obtain ⟨r,b,phy⟩ := ok
    obtain ⟨t,X,sel⟩ := Slip.selected used
    have rate := sel.fits _ (l.u.rated phy.valid.choice)
    rw [delay,timing phy.valid sel,chargePick used sel,show (j ∈ l.c.Z) = True from eq_true late]
    refine ⟨t.back k B bs v,Test.backMass stop rate bs v,?_⟩
    rintro s _ ⟨⟨c,h,eq,rfl⟩,land⟩
    have hit := sel.fits _ h.matched.1
    cases t with
    | central i inner date =>
      obtain ⟨_,a,rfl,d,le,site⟩ := hit
      have same := mem_singleton.mp sel.mem
      subst a
      obtain ⟨⟨lo,hi,_,opt⟩,_⟩ := rate
      have m := markerAt lo site
      have time : B+i-1+1+(4-i) = B+4 := by omega
      have age := (centralGap time land (fun e => by have := (opt e).2; omega) m le).1
      have sm : d ≤ 1 := le.trans (by cases inner <;> decide)
      refine ⟨_,⟨d,le,s,c j,eq,m,land,rfl⟩,MarkBack.anchor (by omega) ?_ time (by omega) m land⟩
      simp only [Test.delay,Test.isEarly,if_true]
      omega
    | band i inner d wt m =>
      obtain ⟨u,le,x,site,tierEq,lt⟩ := hit.2 j sel.mem
      obtain ⟨⟨lo,hi,_⟩,low,p,leD,rfl⟩ := rate
      have top : d ≤ 8 := leD.trans (lastLe ..)
      obtain ⟨z,hz,g⟩ := gridMem (depthTime inner (B+i))
        (show present (Partial.frame (Event.path k s) (B+i-1)) (Event.tapes k c)
          (B+i) inner (depthAt inner (B+i)) u x j from site) low top tierEq
      have sm : u = d-1 ∨ u = d := by
        have q := congrArg Prod.fst g
        unfold gridSite at q
        split at q <;> dsimp only at q <;> omega
      have a := markerAt lo site
      have time : B+i-1+1+(4-i) = B+4 := by omega
      have age := (markGap time land a (le.trans top) (.inl lt)).1
      refine ⟨_,⟨u,le,x,lt,⟨z,hz,g⟩,s,c j,eq,a,land,rfl⟩,
        MarkBack.anchor (by omega) ?_ time (by omega) a land⟩
      simp only [Test.delay,Test.isEarly,bandWeight,decide_eq_true_eq]
      split <;> omega
  refine ⟨fun _ => False,?_,?_⟩
  · intro D h
    rw [eq_empty_iff_forall_notMem.mpr h,sum_empty]
    exact mul_nonneg (l.pointNN B j) (by unfold roleMass; positivity)
  rintro r _ ⟨⟨b,h,_⟩,_⟩
  exact (ok ⟨r,b,h⟩).elim

#print axioms repairBack
end Leg
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
