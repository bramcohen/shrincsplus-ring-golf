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

theorem later (a0 : f.atSite g (a.site (t+g)) (↑(1024+2^g : ℕ)))
    (l : g ≤ i) (u : i < 10)
    (e : f.atSite (i+1) (_root_.Short2755.Primary.RootGame.Alias29.step (a.site (t+i)) bitX) (↑y))
    (hi : y < 2^(i+2)) : y < 2^(i+1)+2^(i-g) := by
  let n := i-g
  have pn : g+n=i := Nat.add_sub_of_le l
  have z := flight a0 n
  rw [Nat.add_assoc t,pn] at z
  have eq := f.stepSite z (f.turnBit bitX)
  rw [unturn] at eq
  have q := eq.symm.trans e
  let k := encode n (turned f a (t+g) n)
  let b := (f.turnBit bitX).toNat
  change (2*(((1024+2^g)*2^n+k:ℕ):ℤ) + (b:ℤ))%2049 = (y:ℤ)%2049 at q
  have bh : b ≤ 1 := by unfold b; cases f.turnBit bitX <;> decide
  have kh : k < 2^n := (index f a (t+g) n).isLt
  have limit : 2^(i+1) ≤ 1024 :=
    (Nat.pow_le_pow_right (by decide : 0<2) u).trans (by decide)
  have nn := Nat.pow_le_pow_right (by decide : 0<2) (show n ≤ i by omega)
  rw [pow_succ] at limit
  rw [pow_succ,pow_succ] at hi
  rw [Nat.add_mul,←pow_add,pn] at q
  rw [pow_succ]
  change y < 2^i*2 + 2^n
  have w : 2*(((1024*2^n+2^i+k:ℕ):ℤ) ) + (b:ℤ) =
      2*((2^i:ℕ):ℤ) - ((2^n:ℕ):ℤ) + 2*k + b + ((2^n:ℕ):ℤ)*2049 := by
    push_cast
    ring
  rw [w,Int.add_mul_emod_self_right] at q
  omega
#print axioms later
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
