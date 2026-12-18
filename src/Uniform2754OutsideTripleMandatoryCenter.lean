import Uniform2754OutsideTriplePhysicalFirst
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Mandatory
open Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 15000

variable {j n s c : ℕ} {k : Fin 3} {r : Ticket} {a : Bucket n} {v : Names n}

private theorem compose {f : FrameOf} {d : ℕ} {z x : ℤ} {y b : Site}
    (w : f.atSite d b z) (e : (FrameOf.mk b f.reverse).atSite c y x) :
    f.atSite (d+c) y (size c*z+x) := by
  cases l : f.reverse <;>
    simp only [FrameOf.atSite,orient,l,Bool.false_eq_true,if_false,if_true,size_add,
      Geometry.same] at w e ⊢
  all_goals
    have eq : ∀ m a b : ℤ, a%2049=b%2049 → (m*a)%2049=(m*b)%2049 := by
      intro m a b h
      rw [Int.mul_emod,Int.mul_emod m b,h]
    have t := eq (size c) _ _ w
    ring_nf at t e ⊢
    omega

/-- A shared center through slot s consumes at least eleven free
directions before the prescribed marker site. -/
theorem center {H : Type} {p : Tapes H} {i : H} {x : ℤ}
    (w : Path) (lo : s ≤ j)
    (common : p.pos i s = w.site s)
    (mark : (FrameOf.mk (Sibling w j) (!w.dir j)).marker p (j+1) c x i) :
    11 ≤ j+1+c-s := by
  by_contra! bad
  let f := FrameOf.mk (w.site s) (!w.dir j)
  let q : Path := ⟨p.pos i,p.dir i,p.follows i⟩
  let u := j-s
  let d := j+1+c-s
  have dEq : d = u+1+c := by unfold d u;omega
  have hd : d ≤ 10 := by unfold d;omega
  have start : f.atSite 0 (q.site s) 0 := by
    change f.atSite 0 (p.pos i s) 0
    rw [common]
    exact f.zeroSite
  have left := flight (p:=w) (x:=0) (t:=s) (show f.atSite 0 (w.site s) 0 by exact f.zeroSite) u
  have right := flight (p:=q) (x:=0) (t:=s) (show f.atSite 0 (q.site s) 0 from start) d
  let z := encode u (turned f w s u)
  let y := encode d (turned f q s d)
  have bound : z < 2^u := small ..
  have avail : y < 2^d := small ..
  simp only [Nat.zero_add,Nat.zero_mul] at left right
  rw [show s+u=j by unfold u;omega] at left
  rw [show s+d=j+1+c by unfold d;omega] at right
  have first : f.atSite (u+1) (Sibling w j) (2*(z:ℤ)) := by
    have h := f.stepSite left false
    have e : f.turnBit false = (!w.dir j) := by
      cases ht : w.dir j <;> simp [f,FrameOf.turnBit,ht]
    rw [e,Bool.toNat_false,Nat.cast_zero,add_zero] at h
    exact h
  have exactSite := compose (c:=c) first (show (FrameOf.mk (Sibling w j) f.reverse).atSite c
    (p.pos i (j+1+c)) (1024+x) from mark.2.2)
  rw [←dEq] at exactSite
  have hit : Geometry.same (y:ℤ) (size c*(2*(z:ℤ))+(1024+x)) := right.symm.trans exactSite
  have cap : 2^d ≤ (1024:ℕ) := Nat.pow_le_pow_right (by decide) hd
  have big : 2^(u+1)*2^c ≤ (1024:ℕ) := by rw [←pow_add,←dEq];exact cap
  have lift : ((z:ℤ)+1)*2*size c ≤ 1024 := by
    have t : (z+1)*2*2^c ≤ (1024:ℕ) :=
      le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ bound)) (by rw [←pow_succ];exact big)
    unfold size
    exact_mod_cast t
  obtain ⟨xl,xh,_⟩ := mark
  have pos : 0 < size c := by unfold size;positivity
  unfold Geometry.same at hit
  have yi : (y:ℤ) < 1024 := by exact_mod_cast lt_of_lt_of_le avail cap
  have nz : 0 ≤ (z:ℤ)*size c := by positivity
  have l : 1024 ≤ size c*(2*(z:ℤ))+(1024+x) := by nlinarith
  have h : size c*(2*(z:ℤ))+(1024+x) < 2049 := by nlinarith
  rw [Int.emod_eq_of_lt (by positivity) (by omega), Int.emod_eq_of_lt (by omega) h] at hit
  omega

#print axioms center
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Mandatory
