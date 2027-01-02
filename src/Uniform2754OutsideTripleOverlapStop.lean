import Uniform2754OutsideTripleOverlapLift
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Overlap
noncomputable section
open Contacts Batch Repair _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000

variable {s d c : ℕ} {f : FrameOf} {x : ℤ} {H : Type} {p : Tapes H} {i : H} {w : Path}

theorem childMiss (hd : d ≤ 8) (mark : f.marker p s 9 x i)
    (top : f.atSite d (w.site (s+d)) (2*size d-1)) (b : Bool)
    (v : p.pos i (s+d+1) = step (w.site (s+d)) b) : False := by
  have h := f.stepSite top (f.turnBit b)
  rw [unturn,←v, Nat.add_assoc s d 1] at h
  obtain ⟨m,eq⟩ : ∃ m,d+1+m=9 := ⟨8-d,by omega⟩
  obtain ⟨z,l,u,e⟩ := FrameOf.advanceSite h m
  rw [eq] at e
  have a : Geometry.same (size m * (2*(2*size d-1)+(f.turnBit b).toNat)+z)
      (1024+x) := e.trans mark.2.2
  have b1 : ((f.turnBit b).toNat:ℤ) ≤ 1 := by cases f.turnBit b <;> decide
  have sz := size_pos d
  have sm := size_pos m
  have nn := mul_nonneg (show 0 ≤ size m by omega)
    (show 0 ≤ 2*(2*size d-1)+((f.turnBit b).toNat:ℤ) by omega)
  have lim := mul_le_mul_of_nonneg_left
    (show 2*(2*size d-1)+((f.turnBit b).toNat:ℤ) ≤ 2*size (d+1)-1 by rw [size_succ]; omega)
    (show 0 ≤ size m by omega)
  rw [mul_sub (size m) (2*size (d+1)),mul_one,mul_left_comm (size m) 2,mul_comm (size m) (size (d+1)),←size_add,eq] at lim
  have xl := mark.1
  have xh := mark.2.1
  unfold Geometry.same at a
  change x ≤ 512 at xh
  rw [show size 9=512 by decide] at lim
  omega

def stop (f : FrameOf) (w : Path) (s d : ℕ) :=
  f.atSite d (w.site (s+d)) (2*size d-1) ∧ w.dir (s+d) = f.turnBit false

theorem lateTurn (hd : d ≤ 8) (mark : f.marker p s 9 x i)
    (top : f.atSite d (w.site (s+d)) (2*size d-1))
    (alt : f.atSite d (p.pos i (s+d)) (1024+2*size d))
    (paid : Used p w (s+d) i) : stop f w s d := by
  refine ⟨top,?_⟩
  rcases paid.2 with u|u|u
  · exact False.elim (childMiss hd mark top _ u)
  · exact False.elim (childMiss hd mark top _ u)
  let b := !(p.dir i (s+d))
  have a := f.stepSite alt (f.turnBit b)
  have g := f.stepSite top (f.turnBit (!(w.dir (s+d))))
  rw [unturn,show step (p.pos i (s+d)) b = _ from u] at a
  rw [unturn] at g
  have eq := Eq.trans (Eq.symm a) g
  cases z : f.reverse <;> cases t : w.dir (s+d) <;> cases bit : b <;>
    simp [FrameOf.turnBit,z,t,bit] at eq ⊢ <;> omega

theorem shape (ld : 1 ≤ d) (hd : d ≤ 8) (hc : c ≤ 9)
    (mark : f.marker p s c x i) (init : f.atSite 0 (w.site s) 1)
    (paid : Used p w (s+d) i) :
    (c=d ∧ x=size d ∧ f.atSite d (w.site (s+d)) (size d)) ∨
      (c=9 ∧ x < size (8-d) ∧ stop f w s d) := by
  obtain ⟨u,l,h,here⟩ := Triple.cone init d
  have a := usedAlias p w paid
  have offers : f.atSite d (p.pos i (s+d)) (1024+(u:ℤ)) ∨
      f.atSite d (p.pos i (s+d)) (1024+(u+1:ℤ)) := by
    cases q : f.reverse <;> simp [AliasSite,FrameOf.atSite,Geometry.same,orient,q] at a here ⊢ <;> omega
  have lo : size d ≤ (u:ℤ) := by unfold size; exact_mod_cast l
  have hi : (u:ℤ) < 2*size d := by
    rw [←size_succ];unfold size;exact_mod_cast h
  rcases offers with e|e
  · rcases collides ld hd hc mark lo hi.le e with v|v
    · left
      rw [←v.2.2]
      exact ⟨v.1,v.2.1.trans v.2.2.symm,here⟩
    omega
  rcases collides ld hd hc mark (y:=(u:ℤ)+1) (by omega) (by omega) e with v|v
  · omega
  right
  rcases v with ⟨rfl,b,cx⟩
  rw [b] at e
  refine ⟨rfl,cx,lateTurn hd mark ?_ e paid⟩
  rw [show 2*size d-1=(u:ℤ) by omega]
  exact here
end
noncomputable section
open Contacts Batch Repair _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000

variable {s d j : ℕ} {f : FrameOf} {w : Path}

theorem stopNoLater (h : d < j) (hj : j ≤ 8) (a : stop f w s d) (b : stop f w s j) :
    False := by
  obtain ⟨m,rfl⟩ : ∃ m, j=d+1+m := ⟨j-(d+1),by omega⟩
  have q := f.stepSite a.1 false
  rw [←a.2, ←w.follows, Nat.add_assoc s d 1,Bool.toNat_false, Nat.cast_zero, add_zero,
    show 2*(2*size d-1) = 2*size (d+1)-2 by rw [size_succ]; omega] at q
  obtain ⟨z,l,u,e⟩ := FrameOf.advanceSite (f:=f) (p:=(⟨fun _ => w.site, fun _ => w.dir,fun _ => w.follows⟩ : Tapes Unit)) (a:=())
    (t:=s) (i:=d+1) q m
  have eq : Geometry.same (size m * (2*size (d+1)-2)+z) (2*size (d+1+m)-1) := Eq.trans e b.1
  rw [mul_sub,mul_left_comm (size m) 2,mul_comm (size m) (size (d+1)),←size_add] at eq
  have cap := size_mono hj
  change size (d+1+m) ≤ 256 at cap
  have le := size_mono (show m ≤ d+1+m by omega)
  unfold Geometry.same at eq
  omega

theorem stopUnique (hd : d ≤ 8) (hj : j ≤ 8) (a : stop f w s d) (b : stop f w s j) :
    d = j := by
  rcases lt_trichotomy d j with z|z|z
  · exact False.elim (stopNoLater z hj a b)
  · exact z
  · exact False.elim (stopNoLater z hd b a)

theorem ticket {n : ℕ} {k : Fin 3} {t : ℕ} {r : Ticket} {e : Token}
    {a : Bucket n} {i : Fin n}
    (used : Used (Event.tapes k a) (Event.path k r) (t+1+d) i)
    (lo : 1≤d) (hi : d ≤ 8) (tok : e ∈ tokens) (hit : At k t r e (a i)) :
    (768 ≤ lower e ∧ (firstFrame k r t).atSite d ((Event.path k r).site (t+1+d)) (size d)) ∨
    (e.1=9 ∧ reach e ≤ 256 ∧ stop (firstFrame k r t) (Event.path k r) (t+1) d) := by
  obtain ⟨h,c⟩ := (mem_tokens _).mp tok
  have mark : (firstFrame k r t).marker (Event.tapes k a) (t+1) e.1 e.2 i :=
    ⟨by omega,by unfold size;exact_mod_cast c,hit.2.2⟩
  rcases shape lo hi (by omega) mark (anchor k r t) used with ⟨u,v,w⟩|⟨u,v,w⟩
  · refine Or.inl ⟨?_,w⟩
    unfold lower
    rw [u,v,sub_mul,one_mul,mul_assoc,←size_add,show d+(9-d)=9 by omega]
    have cap := size_mono (show 9-d ≤ 8 by omega)
    change size (9-d) ≤ 256 at cap
    change 768 ≤ 2*512-size (9-d)
    omega
  · refine Or.inr ⟨u,?_,w⟩
    unfold reach
    rw [u]
    have cap := size_mono (show 8-d ≤ 7 by omega)
    change size (8-d) ≤ 128 at cap
    norm_num
    omega
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Overlap
