import Uniform2754OutsideTripleExceptionChain
import Uniform2754OutsideTripleRepairAlias
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
open Contacts Batch _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000

variable {k : Fin 3} {r x : Ticket} {t : ℕ} {e : Token}
private theorem blockedFarToken (paid : ClassAt k t r false x) (tok : e ∈ tokens) (a : At k t r e x) :
    e.1 = 9 ∧ e.2 ≤ 255 := by
  obtain ⟨u,v⟩ := (mem_tokens _).mp tok
  rcases e with ⟨i,j⟩
  dsimp only at *
  have mark := a.2.2
  let p := Event.tapes k (fun _ : Fin 1 => x)
  have startAt : (firstFrame k r t).atSite 0 (p.pos 0 (t+1+0)) (1024+(2:ℤ)) := paid
  cases i with
  | zero =>
    have eq : Geometry.same (1024+(2:ℤ)) (1024+j) := Eq.trans (Eq.symm startAt) mark
    norm_num [Geometry.same] at eq v
    omega
  | succ i =>
    have q := FrameOf.advanceSite (f:=firstFrame k r t) (p:=p) (t:=t+1) (a:=0) startAt (i+1)
    rw [Nat.zero_add] at q
    obtain ⟨z,l,h,g⟩ := Geometry.lift q
    have eq : Geometry.same z (1024+j) := Eq.trans g mark
    have s := size_mono (show i ≤ 8 by omega)
    change size i ≤ 256 at s
    have jj : (j:ℤ) ≤ size (i+1) := by unfold size; exact_mod_cast v
    rw [size_succ] at jj
    have := size_pos i
    unfold Geometry.same at eq
    by_cases small : i ≤ 7
    · have d := size_mono small
      change size i ≤ 128 at d
      omega
    omega


/-- A charged alias shadows at most four adjacent probes on the 12-unit grid. -/
theorem blockedLate {b z : ℕ}
    (a : AliasSite ((Event.path k x).site (t+1)) ((Event.path k r).site (t+1)))
    (hb : b<40) (_hz : z<40) (le : b+4 ≤ z) (hit : Blocked k t r x b) :
    ¬ Blocked k t r x z := by
  obtain ⟨e,u,h,v⟩ := hit
  rintro ⟨f,w,g,y⟩
  have eq := one (a:= fun _ : Fin 1 => x) (h:=0) u w v y
  subst f
  have l := h.1
  have r := g.2
  rcases classify a with near | far
  · rw [nearToken near u v] at l
    change (512:ℤ) < (denseStart b:ℤ) + 37 at l
    unfold denseStart at l
    omega
  have i := (blockedFarToken far u v).1
  simp [lower,reach,denseStart,denseJump,i,size] at l r
  omega

#print axioms blockedLate
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
