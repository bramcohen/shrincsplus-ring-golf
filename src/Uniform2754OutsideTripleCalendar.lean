import Uniform2754OrdinaryHistoryPositive
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 14000
variable {H : Type} {f : FrameOf} {p : Tapes H} {t : ℕ}
 {x y z : H} {s : Fin 3}
theorem calendarComplete
  (a : f.marker p t (far s) 0 x) (b : f.marker p t 1 1 y)
  (c : f.marker p t (near s) (size (near s)) z) :
  Complete f p t 11 [⟨far s,0,x⟩,⟨1,1,y⟩,⟨near s,size (near s),z⟩] := by
 fin_cases s <;>
  exact .take ⟨⟨by norm_num [Cover.profile,Cover.L,Cover.R,far,near,size],a⟩,by norm_num [Cover.profile,Cover.L,Cover.R,far,near,size],by norm_num [Cover.profile,Cover.L,Cover.R,far,near,size]⟩ (by norm_num [Cover.profile,Cover.L,Cover.R,far,near,size])
   (.take ⟨⟨by norm_num [Cover.profile,Cover.L,Cover.R,far,near,size],b⟩,by norm_num [Cover.profile,Cover.L,Cover.R,far,near,size],by norm_num [Cover.profile,Cover.L,Cover.R,far,near,size]⟩ (by norm_num [Cover.profile,Cover.L,Cover.R,far,near,size])
   (.take ⟨⟨by norm_num [Cover.profile,Cover.L,Cover.R,far,near,size],c⟩,by norm_num [Cover.profile,Cover.L,Cover.R,far,near,size],by norm_num [Cover.profile,Cover.L,Cover.R,far,near,size]⟩ (by norm_num [Cover.profile,Cover.L,Cover.R,far,near,size]) .done))
theorem calendarBlocked
  (a : f.marker p t (far s) 0 x) (b : f.marker p t 1 1 y)
  (c : f.marker p t (near s) (size (near s)) z)
  (u : ℤ) (lo : 0 ≤ u) (hi : u < size 11) :
  f.blocked p t 11 u := by
 change u < 2048 at hi
 by_cases l : u < 512
 · refine ⟨far s,by fin_cases s <;> decide,0,x,a,?_⟩
   fin_cases s <;> simp [FrameOf.covers,far,size] <;> omega
 by_cases m : u < 1536
 · exact ⟨1,by decide,1,y,b,by simp [FrameOf.covers,size];omega⟩
 refine ⟨near s,by fin_cases s <;> decide,_,z,c,?_⟩
 fin_cases s <;> simp [FrameOf.covers,near,size] <;> omega
variable {j n : ℕ} {k : Fin 3} {r : Ticket} {u : Bucket n}
theorem pins_shape {v : Names n} (e : pins j k u r v) : shape j 3 k n u r :=
 ⟨e.1,_,calendarComplete (s:=v.1) e.2.1 e.2.2.1 e.2.2.2,rfl⟩
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
