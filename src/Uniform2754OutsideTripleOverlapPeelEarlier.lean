import Uniform2754OutsideTripleOverlapPeelLater
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
open Contacts Batch _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
variable {n : ℕ} {k : Fin 3} {t j b : ℕ} {r : Ticket} {a : Bucket n} {i : Fin n}

private theorem afterUsed {H : Type} {p : Tapes H} {w : Path} {u : H}
    (used : Used p w j u) :
    Close p w (j+1) u 2 ∧ (¬Extra p w j u → Close p w (j+1) u 1) := by
  by_cases e : Extra p w j u
  · obtain ⟨z,h,_,l,v,_⟩ := releaseSize p w (sendRelease p w e)
    exact ⟨⟨z,l,v,h⟩,fun ne => False.elim (ne e)⟩
  have inc : p.incoming (w.cursor j) u ≠ 0 := fun h => e ⟨used,h⟩
  rw [incomingEq,if_neg used.1] at inc
  split at inc
  · rename_i visit
    obtain ⟨d,hd⟩ : ∃ d : Bool, p.pos u (j+1) = Alias29.step (w.site j) d := by
      rcases visit with left|right
      · exact ⟨false,left⟩
      exact ⟨true,right⟩
    have cl : Close p w (j+1) u 1 := by
      refine ⟨(d.toNat:ℤ)-(w.dir j).toNat,?_,?_,?_⟩
      · cases d <;> cases w.dir j <;> decide
      · cases d <;> cases w.dir j <;> decide
      rw [hd,w.follows]
      simp [Alias29.step,Geometry.same]
    obtain ⟨z,l,v,h⟩ := cl
    exact ⟨⟨z,by omega,by omega,h⟩,fun _ => ⟨z,l,v,h⟩⟩
  contradiction

theorem earlier {u : ℕ} (hb : b ≤ 1) (eq : t=j+u)
    (hit : At k t r (0,b) (a i))
    (used : Used (Event.tapes k a) (Event.path k r) j i) :
    9 ≤ u ∧ (b=1 → u=9 → Extra (Event.tapes k a) (Event.path k r) j i) := by
  let p := Event.tapes k a
  let w := Event.path k r
  let f := firstFrame k r t
  have far (z : ℤ) (h : Geometry.same z ((p.pos i (j+1+u)).val-(w.site (j+1+u)).val : ℤ))
      (lz : -(1023+(b:ℤ)) < z) (hz : z < 1023+(b:ℤ)) : False := by
    have he : f.atSite 0 (p.pos i (t+1)) (1024+(b:ℤ)) := hit.2.2
    have ha : f.atSite 0 (w.site (t+1)) 1 := anchor k r t
    rw [show j+1+u = t+1 by omega] at h
    cases q : f.reverse <;>
      simp [FrameOf.atSite,Geometry.same,orient,q,size] at he ha h <;> omega
  obtain ⟨tw,one⟩ := afterUsed (p:=p) (w:=w) used
  constructor
  · by_contra! bad
    obtain ⟨d,l,h,x⟩ := tw
    obtain ⟨z,c,low,high,_⟩ := gapBound (physicalGap p w (j+1) u i x) l h
    have v := size_mono (show u ≤ 8 by omega)
    change _ ≤ 256 at v
    exact far z c (by omega) (by omega)
  intro h e
  by_contra bad
  obtain ⟨d,l,h',x⟩ := one bad
  obtain ⟨z,c,low,high,_⟩ := gapBound (physicalGap p w (j+1) u i x) l h'
  have v := size_mono (show u ≤ 9 by omega)
  change _ ≤ 512 at v
  exact far z c (by omega) (by omega)

#print axioms earlier
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
