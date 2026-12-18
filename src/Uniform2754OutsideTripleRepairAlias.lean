import Uniform2754OutsideTripleRepairGreedy
import Uniform2754OutsideTripleRepairReuse
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
open Contacts Batch _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000

variable {k : Fin 3} {r x : Ticket} {t : ℕ} {e : Token}
def ClassAt (k : Fin 3) (t : ℕ) (r : Ticket) (near : Bool) (x : Ticket) :=
  (firstFrame k r t).atSite 0 ((Event.path k x).site (t+1)) (if near then 1025 else 1026)

theorem classify (aliased : AliasSite ((Event.path k x).site (t+1)) ((Event.path k r).site (t+1))) :
    ClassAt k t r true x ∨ ClassAt k t r false x := by
  rw [(Event.path k r).follows t] at aliased
  unfold ClassAt firstFrame Sibling
  cases u : (Event.path k r).dir t <;>
    simp [u,FrameOf.atSite,orient,size,AliasSite,Geometry.same,_root_.Short2755.Primary.RootGame.Alias29.step] at aliased ⊢ <;> omega

theorem nearToken (paid : ClassAt k t r true x) (tok : e ∈ tokens) (a : At k t r e x) :
    e = (0,1) := by
  obtain ⟨u,v⟩ := (mem_tokens _).mp tok
  let p := Event.tapes k (fun _ : Fin 1 => x)
  have oneAt : (firstFrame k r t).marker p (t+1) 0 1 0 := ⟨by norm_num,by decide,paid⟩
  have mark : (firstFrame k r t).marker p (t+1) e.1 e.2 0 :=
    ⟨by omega,by unfold size;exact_mod_cast v,a.2.2⟩
  obtain ⟨i,j⟩ := FrameOf.oneMark mark oneAt (by omega) (by decide)
  exact Prod.ext i (show e.2=1 by omega)

private theorem farToken (paid : ClassAt k t r false x) (tok : e ∈ tokens) (a : At k t r e x) :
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

def loProbe (near : Bool) := if near then 0 else 12
def hiProbe (near : Bool) := if near then 12 else 24

theorem silent {near : Bool} (paid : ClassAt k t r near x) (tok : e ∈ tokens)
    {b : ℕ} (l : loProbe near ≤ b) (h : b < hiProbe near) (hit : Hits b e) :
    ¬ At k t r e x := by
  intro v
  cases near
  · obtain ⟨i,j⟩ := farToken paid tok v
    have z := hit.2
    change 12 ≤ b at l
    rw [jump,reach,i] at z
    norm_num at z
    omega
  rw [nearToken paid tok v] at hit
  have z := hit.1
  change b < 12 at h
  change (512:ℤ) < (start b:ℤ)+37 at z
  unfold start at z
  omega

theorem farSkip (paid : ClassAt k t r false x) :
    ∃ d : ℕ, d < 12 ∧ ∀ e ∈ tokens, ∀ b, b ≠ d → b < 24 → Hits b e → ¬ At k t r e x := by
  by_cases h : ∃ e ∈ tokens, ∃ d, d < 24 ∧ Hits d e ∧ At k t r e x
  · obtain ⟨e,u,d,hd,h,v⟩ := h
    have low : d < 12 := by
      by_contra! ne
      exact silent paid u ne hd h v
    refine ⟨d,low,?_⟩
    intro f w b ne _ g z
    have eq := one (a:= fun _ : Fin 1 => x) (h:=0) u w v z
    subst f
    obtain ⟨i,j⟩ := farToken paid u v
    have l := h.1
    have r := g.1
    have m := (jump_iff _ _).mp h.2
    have n := (jump_iff _ _).mp g.2
    simp [lower,reach,start,i,size] at l r m n
    omega
  exact ⟨0,by decide,fun e u b _ hb g z => h ⟨e,u,b,hb,g,z⟩⟩

#print axioms farSkip
#print axioms classify
#print axioms silent
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
