import Uniform2754OutsideTripleOverlapGeometry
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Overlap
open Contacts Batch Repair _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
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

#print axioms ticket
#print axioms stopUnique
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Overlap
