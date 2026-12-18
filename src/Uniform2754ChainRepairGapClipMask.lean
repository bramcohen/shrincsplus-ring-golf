import Uniform2754ChainRepairGapClipFlags
import Alias29ContactsPairRankBits
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

namespace Single
def slotMass (x y : ℕ) (m : Mask) : ℕ :=
  halfMass x (demand (Paired.hue (m:=m)) false / 2) *
    halfMass y (demand (Paired.hue (m:=m)) true / 2) *
    if m.Nonempty then 1 else 4

def fourBits (x y : ℕ) (i a c r : Bool) :=
  halfMass x (i.toNat+a.toNat) * halfMass y (c.toNat+r.toNat) *
    if i || a || c || r then 1 else 4

theorem bitMass (x y : ℕ) (i a c r : Bool) :
    slotMass x y (fromBits ![i,a,c,r]) = fourBits x y i a c r := by
  have d : ∀ i a c r : Bool,
      demand (Paired.hue (m:=fromBits ![i,a,c,r])) false=2*(i.toNat+a.toNat) ∧
      demand (Paired.hue (m:=fromBits ![i,a,c,r])) true=2*(c.toNat+r.toNat) := by decide +kernel
  have e : (fromBits ![i,a,c,r]).Nonempty ↔ (i || a || c || r)=true := by
    simp [fromBits,masksEquiv,Finset.Nonempty,Fin.exists_fin_succ,or_assoc]
  simp [slotMass,(d i a c r).1,(d i a c r).2,e,fourBits]

theorem totalFlags (x y : ℕ) (i : Bool) :
    (∑ d : Mask,slotMass x y (needMask i d)) +
    (∑ d : Mask,slotMass x y (needMask (!i) d)) =
      2 * (3*8^(x+y)+allMass x*allMass y) := by
  have pair (i : Bool) : (∑ d : Mask,slotMass x y (needMask i d)) =
      2 * trio (fourBits x y i) := by
    have a := splitPending i false (fun m _ => slotMass x y m)
    have b := splitPending i true (fun m _ => slotMass x y m)
    simp only [bitMass] at a b
    have h := congrArg₂ (· + ·) a b
    rw [←sum_add_distrib] at h
    refine (sum_congr rfl ?_).trans (h.trans (by rw [two_mul]))
    intro d _; cases pending d <;> simp
  have m (n : ℕ) : halfMass n 0=8^n := by simp [halfMass]
  rw [pair,pair,pow_add,allMass,allMass]
  cases i <;> norm_num [trio,fourBits,Bool.toNat,m] <;> ring

theorem grant (x y : ℕ) (i : Bool) (lo : 0<x+y) (hi : x+y≤73) :
    (∑ d : Mask,slotMass x y (needMask i d)) ≤ 4*16^(x+y) := by
  have z := totalFlags x y i
  have e := twoSides x y lo hi
  omega
#print axioms grant
end Single
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
