import Uniform2754ChainOrderedProofSeparate
import Uniform2754ChainOrderedProofDue
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {n j h : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}
    {xs : List (Cover.Mark (Fin n))} (v : Population k n j x)

theorem reflectMarker {s u : Site} {b : Bool} {l : ℕ} {q : ℤ}
    (e : (FrameOf.mk s b).atSite l u (1024+q)) (lo : 0≤q) (hi : q ≤ size l) (c : Bool) :
    ∃ z : ℤ, 0≤z ∧ z ≤ size l ∧ (FrameOf.mk s c).atSite l u (1024+z) := by
  by_cases h : b=c
  · exact ⟨q,lo,hi,h ▸ e⟩
  refine ⟨size l-q,by omega,by omega,?_⟩
  unfold FrameOf.atSite Geometry.orient Geometry.same at *
  cases b <;> cases c <;> simp at h e ⊢ <;> omega

theorem lateCone {w : Path} {t : ℕ} {f : FrameOf} (base : f.atSite 0 (w.site t) 1)
    (d l : ℕ) (z : ℤ) (s : Site)
    (e : (siblingFrame w (t+d)).atSite l s (1024+z)) (lo : 0 ≤ z) (hi : z ≤ size l) :
    ∃ y : ℕ, 2^(d+1+l) ≤ y ∧ y ≤ 2^(d+1+l+1) ∧ f.atSite (d+1+l) s (↑(1024+y:ℕ)) := by
  obtain ⟨u,v,m,p⟩ := cone base d
  have a := f.stepSite p (f.turnBit (!(w.dir (t+d))))
  rw [unturn] at a
  let b := (f.turnBit (!(w.dir (t+d)))).toNat
  have bl : b ≤ 1 := by unfold b;cases f.turnBit _ <;> decide
  let r := 2*u+b
  have site : f.atSite (d+1) (Sibling w (t+d)) (r:ℤ) := by
    unfold r b;push_cast;exact a
  obtain ⟨y,yl,yh,ye⟩ := reflectMarker e lo hi f.reverse
  have u1 : 2^(d+1) ≤ r := by unfold r;rw [pow_succ];omega
  have u2 : r+1 ≤ 2^(d+1+1) := by unfold r;rw [pow_succ];omega
  have addr := combineFrames (f:=f) (g:=⟨Sibling w (t+d),f.reverse⟩) rfl site ye
  have lower := Nat.mul_le_mul_left (2^l) u1
  have upper := Nat.mul_le_mul_left (2^l) u2
  rw [mul_comm,←pow_add] at lower
  rw [mul_comm _ (2^(d+1+1)),←pow_add,Nat.mul_add,mul_one,show d+1+1+l=d+1+l+1 by omega] at upper
  have ymax : y.toNat ≤ 2^l := by unfold size at yh;exact_mod_cast Int.toNat_le.mpr (by exact_mod_cast yh)
  refine ⟨2^l*r+y.toNat,by omega,by omega,?_⟩
  have eq : (↑(1024+(2^l*r+y.toNat):ℕ):ℤ)= size l*r+(1024+y) := by
    unfold size
    push_cast
    rw [Int.toNat_of_nonneg yl]
    ring
  rw [eq]
  exact addr
#print axioms lateCone
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
