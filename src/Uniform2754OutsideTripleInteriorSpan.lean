import Uniform2754OutsideTripleOwnerSchedule
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Interior.Schedule
open Finset Contacts Batch _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 22000
variable {n s j : ℕ} {k : Fin 3} {r : Ticket} {a : Bucket n} {i : Fin n} {e : Token}

private theorem nearby {H : Type} {p : Tapes H} {w : Path} {u : H}
    (used : Used p w s u) : Close p w (s+1) u 2 := by
  by_cases x : Extra p w s u
  · obtain ⟨z,h,_,l,v,_⟩ := releaseSize p w (sendRelease p w x)
    exact ⟨z,l,v,h⟩
  have inc : p.incoming (w.cursor s) u ≠ 0 := fun h => x ⟨used,h⟩
  rw [incomingEq,if_neg used.1] at inc
  split at inc
  · rename_i visit
    obtain ⟨d,hd⟩ : ∃ d : Bool, p.pos u (s+1) = Alias29.step (w.site s) d := by
      rcases visit with left|right
      · exact ⟨false,left⟩
      exact ⟨true,right⟩
    refine ⟨(d.toNat:ℤ)-(w.dir s).toNat,?_,?_,?_⟩
    · cases d <;> cases w.dir s <;> decide
    · cases d <;> cases w.dir s <;> decide
    rw [hd,w.follows]
    simp [Alias29.step,Geometry.same]
  contradiction

theorem previous (lt : s < j) (mem : e ∈ tokens) (hit : At k j r e (a i))
    (used : Used (Event.tapes k a) (Event.path k r) s i) : s+9 ≤ j+e.1 := by
  by_contra! bad
  let d := j+e.1-s
  have du : d ≤ 8 := by unfold d;omega
  have ce : e.1+1 ≤ 8 := by omega
  have eq : s+1+d = j+1+e.1 := by unfold d;omega
  let p := Event.tapes k a
  let w := Event.path k r
  let f := firstFrame k r j
  obtain ⟨g,l,h,x⟩ := nearby (p:=p) (w:=w) used
  obtain ⟨z,q,low,high,_⟩ := gapBound (physicalGap p w (s+1) d i x) l h
  have v := size_mono du
  change _ ≤ 256 at v
  have u := size_mono ce
  change _ ≤ 256 at u
  rw [eq] at q
  have he : f.atSite e.1 (p.pos i (j+1+e.1)) (1024+e.2) := hit.2.2
  obtain ⟨y,ly,hy,ha⟩ := Triple.cone (f:=f) (w:=w) (anchor k r j) e.1
  have le : e.2 ≤ y := ((mem_tokens _).mp mem).2.trans ly
  have yu : (y:ℤ) < size (e.1+1) := by unfold size;exact_mod_cast hy
  cases rev : f.reverse <;>
    simp [FrameOf.atSite,Geometry.same,orient,rev] at he ha q <;> omega

theorem room (S : Schedule n) (mem : e ∈ tokens) (hit : At k j r e (a i))
    (seen : ∀ s∈S.times i,Used (Event.tapes k a) (Event.path k r) s i)
    (pre : ∀ s∈S.times i,s<j) (s : ℕ) (hs : s∈S.times i) :
    s+S.span (j+e.1) i ≤ j+e.1 := by
  have l := previous (pre s hs) mem hit (seen s hs)
  by_cases h : j+e.1-s=9
  · have hm : i ∈ S.prior (j+e.1) 9 :=
      mem_filter.mpr ⟨mem_univ _,by omega,by rwa [show j+e.1-9=s by omega]⟩
    rw [span,if_pos hm]
    omega
  by_cases h' : j+e.1-s=10
  · have hm : i ∈ S.prior (j+e.1) 10 :=
      mem_filter.mpr ⟨mem_univ _,by omega,by rwa [show j+e.1-10=s by omega]⟩
    unfold span
    split_ifs <;> omega
  have := S.interval (j+e.1) i
  omega

#print axioms room
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Interior.Schedule
