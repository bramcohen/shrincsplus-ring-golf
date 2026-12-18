import Uniform2754OutsideTripleOverlapPeel
import Uniform2754OutsideTripleOverlapStop
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
open Contacts Batch _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000

theorem noNearby {n : ℕ} {k : Fin 3} {t d b : ℕ} {r : Ticket}
    {a : Bucket n} {i : Fin n} (hb : b ≤ 1) (lo : 1 ≤ d) (hi : d ≤ 8+b)
    (hit : At k t r (0,b) (a i))
    (used : Used (Event.tapes k a) (Event.path k r) (t+1+d) i) : False := by
  by_cases h : d ≤ 8
  · have tok : (0,b) ∈ tokens := (mem_tokens _).mpr ⟨by simp,hb⟩
    rcases Overlap.ticket used lo h tok hit with ⟨u,_⟩ | ⟨u,_⟩
    · norm_num [lower,size] at u
      omega
    exact absurd u (by simp)
  obtain rfl : d=9 := by omega
  obtain rfl : b=1 := by omega
  let f := firstFrame k r t
  let p := Event.tapes k a
  let w := Event.path k r
  have init : f.atSite 0 (w.site (t+1)) 1 := anchor k r t
  obtain ⟨u,l,v,here⟩ := Triple.cone init 9
  have al := usedAlias p w used
  have offers : f.atSite 9 (p.pos i (t+1+9)) (1024+(u:ℤ)) ∨
      f.atSite 9 (p.pos i (t+1+9)) (1024+(u+1:ℤ)) := by
    cases q : f.reverse <;> simp [AliasSite,FrameOf.atSite,Geometry.same,orient,q] at al here ⊢ <;> omega
  have seed : f.atSite 0 (p.pos i (t+1+0)) 1025 := hit.2.2
  obtain ⟨z,zl,zu,eq⟩ := FrameOf.advanceSite (f:=f) (p:=p) (t:=t+1) (a:=i) (i:=0) seed 9
  change z < 512 at zu
  norm_num at l v
  rcases offers with alt|alt
  · have e : Geometry.same (512*1025+z) (1024+(u:ℤ)) := Eq.trans eq alt
    norm_num [Geometry.same] at e
    omega
  have e : Geometry.same (512*1025+z) (1024+(u+1:ℤ)) := Eq.trans eq alt
  norm_num [Geometry.same] at e
  omega

#print axioms noNearby
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
