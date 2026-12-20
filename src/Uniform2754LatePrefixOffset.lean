import Uniform2754LatePrefixSticky
import Uniform2754HighSourceFrame

/-! Convert the physical displacement to the signed release-frame
coordinate used by the census. Reflection preserves the fee. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


namespace Prefix
variable {y : Fin n → Ticket} {tr : Trace n j} {t : ℕ} {i : Fin n}

theorem touched_gap (h : Legal k x y tr) (hit : i ∈ touched k x y tr t) :
    let d := gap k x (y i) (t+1)
    d.natAbs ≤ 4 ∧ shifted ((Event.path k x).site (t+1))
      ((Event.path k (y i)).site (t+1)) d := by
  suffices ∃ d : ℤ, d.natAbs ≤ 4 ∧ shifted ((Event.path k x).site (t+1))
      ((Event.path k (y i)).site (t+1)) d by
    obtain ⟨d,small,site⟩ := this
    dsimp only
    rw [gap_eq small site]
    exact ⟨small,site⟩
  rcases mem_union.mp hit with busy|single
  · rcases mem_union.mp busy with act|wait
    · have same := (mem_active.mp act).2
      unfold central at same
      let v := Event.path k (y i)
      let w := Event.path k x
      refine ⟨(v.dir t).toNat - ((w.dir t).toNat : ℤ),?_,?_⟩
      · cases v.dir t <;> cases w.dir t <;> decide
      · rw [Path.follows,Path.follows,same]
        unfold shifted Geometry.same
        simp only [Alias29.step,v,w]
        omega
    · obtain ⟨d,site,small⟩ := (pending_small h (mem_filter.mp wait).2).2
      exact ⟨d,small,site⟩
  · obtain ⟨u,z,rfl,e⟩ := (mem_filter.mp single).2
    obtain ⟨far,_,_,site⟩ := serves_pin _ _ _ _ (h.single u i z e).2.2
    exact ⟨_,by rw [direct_size]; split_ifs <;> decide,site⟩

def signedGap (k : Fin 3) (x v : Ticket) (j t : ℕ) :=
  if (Event.path k x).dir j then gap k x v t else -gap k x v t

theorem signed_abs (k : Fin 3) (x v : Ticket) (j t : ℕ) :
    (signedGap k x v j t).natAbs = (gap k x v t).natAbs := by
  unfold signedGap
  split <;> simp

theorem signed_site {v : Ticket} (j : ℕ)
    (site : shifted ((Event.path k x).site t) ((Event.path k v).site t) (gap k x v t)) :
    (releaseFrame (Event.path k x) j t).atSite 0 ((Event.path k v).site t) (signedGap k x v j t) := by
  unfold shifted Geometry.same at site
  cases e : (Event.path k x).dir j <;>
    simp [FrameOf.atSite,releaseFrame,Geometry.orient,Geometry.size,Geometry.same,signedGap,e] <;> omega

#print axioms touched_gap
#print axioms signed_site
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
