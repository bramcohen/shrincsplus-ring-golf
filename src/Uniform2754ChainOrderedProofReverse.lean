import Uniform2754ChainOrderedProofStop
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 14000
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
variable {a : Path} {f : FrameOf} {t g i y : ℕ} {bitX : Bool}

theorem earlier (a0 : f.atSite g (a.site (t+g)) (↑(1024+2^g : ℕ)))
    (l : i < g) (u : g ≤ 8)
    (e : f.atSite (i+1) (_root_.Short2755.Primary.RootGame.Alias29.step (a.site (t+i)) bitX) (↑y))
    (lo : 2^(i+1) ≤ y) (hi : y < 2^(i+2)) : False := by
  have m : 2^g ≤ 256 := (Nat.pow_le_pow_right (by decide : 0<2) u).trans (by decide)
  have actual : ∃ z : ℕ, z ≤ 2^(i+2) ∧
      f.atSite (i+1) (a.site (t+(i+1))) (↑z) := by
    rw [←Nat.add_assoc,a.follows]
    have pos : 0 < y := lt_of_lt_of_le (by positivity) lo
    by_cases h : a.dir (t+i)=bitX
    · rw [h]
      exact ⟨y,hi.le,e⟩
    cases q : f.reverse <;> cases v : a.dir (t+i) <;> cases bitX <;>
      simp [v] at h
    all_goals
      simp [FrameOf.atSite,Geometry.same,orient,q,_root_.Short2755.Primary.RootGame.Alias29.step] at e
      first
      | refine ⟨y+1,by omega,?_⟩
        simp [FrameOf.atSite,Geometry.same,orient,q,_root_.Short2755.Primary.RootGame.Alias29.step] <;> omega
      | refine ⟨y-1,by omega,?_⟩
        simp [FrameOf.atSite,Geometry.same,orient,q,_root_.Short2755.Primary.RootGame.Alias29.step] <;> omega
  obtain ⟨z,hz,r⟩ := actual
  let n := g-(i+1)
  have pn : i+1+n=g := by unfold n; omega
  have b := landing (y:=1024+2^g) (n:=n) r (by rw [Nat.add_assoc t,pn]; exact a0) (by omega)
  have v := (index f a (t+(i+1)) n).isLt
  have lim := Nat.mul_le_mul_right (2^n) hz
  rw [←pow_add,show i+2+n=g+1 by omega,pow_succ] at lim
  have s := Nat.pow_le_pow_right (by decide : 0<2) (show n ≤ g by omega)
  rw [Nat.mod_eq_of_lt (by omega)] at b
  omega
#print axioms earlier
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
