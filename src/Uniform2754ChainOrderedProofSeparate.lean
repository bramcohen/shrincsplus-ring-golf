import Uniform2754ChainOrderedProofForward
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 14000

open _root_.Short2755.Primary.RootGame.Alias29.Geometry
variable {a : Path} {f : FrameOf} {t g i y x : ℕ}

theorem jump (a0 : f.atSite g (a.site (t+g)) (↑(1024+x : ℕ))) (h : g < i)
    (e : f.atSite i (a.site (t+i)) (↑(1024+y : ℕ))) :
    ∃ d : ℤ, -((2^(i-g-1):ℕ):ℤ) ≤ d ∧ d < ((2^(i-g-1):ℕ):ℤ) ∧
      Geometry.same (↑(x*2^(i-g):ℕ)+d) (↑(1024+y:ℕ)) := by
  let n := i-g
  let p := 2^(n-1)
  have pn : g+n=i := Nat.add_sub_of_le h.le
  have sn : 2^n=p*2 := by
    unfold p
    conv => lhs; rw [show n=n-1+1 by omega,pow_succ]
  let b := encode n (turned f a (t+g) n)
  have bh : b < 2^n := (index f a (t+g) n).isLt
  have z := flight a0 n
  rw [Nat.add_assoc t,pn] at z
  have q := z.symm.trans e
  change (((1024+x)*2^n+b:ℕ):ℤ)%2049 = (↑(1024+y:ℕ):ℤ)%2049 at q
  have w : (((1024+x)*2^n+b:ℕ):ℤ) =
      ((x*2^n:ℕ):ℤ) + ((b:ℤ)-p) + (p:ℤ)*2049 := by
    rw [sn];push_cast;ring
  rw [w,Int.add_mul_emod_self_right] at q
  refine ⟨(b:ℤ)-p,?_,?_,q⟩
  all_goals change _ < _ at bh;rw [sn] at bh;unfold p n at *;omega

theorem separate (a0 : f.atSite g (a.site (t+g)) (↑(1024+x : ℕ))) (l : x ≤ 2^g) (g8 : g ≤ 8)
    (e : f.atSite i (a.site (t+i)) (↑(1024+y : ℕ))) (yl : 2^i ≤ y) (yh : y ≤ 2^(i+1))
    (u : i < 9 ∨ (i < 10 ∧ x ≠ 0)) : i=g ∧ x=2^g ∧ y=2^g := by
  have small := Nat.pow_le_pow_right (by decide : 0<2) g8
  change 2^g ≤ 256 at small
  rcases lt_trichotomy g i with h|h|h
  · obtain ⟨d,lo,hi,q⟩ := jump a0 h e
    have xh := Nat.mul_le_mul_right (2^(i-g)) l
    rw [←pow_add,Nat.add_sub_of_le h.le] at xh
    have half := Nat.pow_le_pow_right (by decide : 0<2) (show i-g-1 ≤ i by omega)
    have full := Nat.pow_le_pow_right (by decide : 0<2) (show i ≤ 9 by omega)
    change 2^i ≤ 512 at full
    rw [pow_succ] at yh
    exfalso
    apply different _ _ q
    · omega
    rcases u with z|z
    · have zz := Nat.pow_le_pow_right (by decide : 0<2) (show i ≤ 8 by omega)
      change 2^i ≤ 256 at zz
      omega
    have b := Nat.le_mul_of_pos_left (2^(i-g)) (show 0<x by omega)
    have r := Nat.pow_le_pow_right (by decide : 0<2) (show i-g-1 ≤ i-g by omega)
    omega
  · subst i
    have eq := a0.symm.trans e
    change (↑(1024+x:ℕ):ℤ)%2049=(↑(1024+y:ℕ):ℤ)%2049 at eq
    rw [pow_succ] at yh
    omega
  obtain ⟨d,lo,hi,q⟩ := jump e h a0
  have half := Nat.pow_le_pow_right (by decide : 0<2) (show g-i-1 ≤ g by omega)
  have bound := Nat.mul_le_mul_right (2^(g-i)) yh
  rw [←pow_add,show i+1+(g-i)=g+1 by omega,pow_succ] at bound
  exact (different (by omega) (by omega) q).elim
#print axioms separate
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
