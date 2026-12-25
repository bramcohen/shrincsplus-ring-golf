import Uniform2752UnrankSplit
import Uniform2752Draw
import VerificationRankTests

/-! The four candidate layers, from a 112-bit rank to a vector of
64-bit digits. Use the 8V input both for the clip test and for the
loop bound V. The image still has to realize the arithmetic and
supply the correct register and memory contents. -/

namespace Alias29.U2752.Unrank
open VerifyPlan (candidate)
open RankTests (scaled clip clip_test)
open Uniform2752.CountScreen
open Uniform2752.Rank.WordScan
open Uniform2753.CountScreen (Digits)
open Uniform2753.CountScreen.Rates (hits)
set_option autoImplicit false

def widths (i : Fin 4) (x6 : W) : Digits ((layer i.val).plain + 9) :=
  fun j => if i.val % 2 = 0 then 54 else if clip x6 ∧ j.val = 0 then 42 else 43

theorem widths_eq (i : Fin 4) :
    widths i (scaled candidate i) = (layer i.val).widths := by
  have eq : i = 3 ↔ i.val = 3 := Fin.ext_iff
  funext j
  simp only [widths, geometry.2.2 i.val i.isLt j, (clip_test i).1, decide_eq_true_eq, eq]

theorem target : ∀ i : Fin 4,
    (scaled candidate i >>> 3).toNat = newV i.val ∧ newV i.val < 436 := by decide +kernel

def decode (i : Fin 4) (x6 : W) (z : BitVec 112) :=
  run (widths i x6) (x6 >>> 3) (z.setWidth 128)

theorem decode_eq (i : Fin 4) (x6 : W) (hx : x6 = scaled candidate i)
    (z : BitVec 112) (hz : z.toNat < newNX i.val) :
    unpack (decode i x6 z) = unrank (layer i.val) z.toNat := by
  have len : (layer i.val).plain + 9 ≤ 22 := by rw [geometry.2.1 i.val i.isLt]; omega
  have width : ∀ j, (layer i.val).widths j ≤ 54 := by
    intro j
    rw [geometry.2.2 i.val i.isLt j]
    split_ifs <;> decide
  obtain ⟨sum, small⟩ := target i
  have zval : (z.setWidth 128).toNat = z.toNat := BitVec.toNat_setWidth_of_le (by decide)
  rw [← (counts i.isLt).1] at hz
  rw [decode, hx, widths_eq, run_ok _ len width _ _ (sum.trans_lt small)
    (by rw [zval, sum]; exact hz), sum, zval]
  rfl

/-- Drop the word decoder into the 144-bit draw. The equality includes
the rejected tail, where no unranking is performed. -/
def draw (i : Fin 4) (x : BitVec 144) : Option (Draw.Entry i.val) :=
  let qr := Draw.divide i.val x
  if qr.1 < BitVec.ofNat 64 (hits * newCT i.val) then
    let c := ((qr.1 % BitVec.ofNat 64 (newCT i.val)).setWidth 16).toNat
    let z := qr.2.setWidth 112
    some ⟨c, z.toNat, unpack (decode i (scaled candidate i) z)⟩
  else none

theorem draw_eq (i : Fin 4) (x : BitVec 144) : draw i x = Draw.decode i.val x := by
  obtain ⟨n, _, _, size, _⟩ := Draw.widths _ i.isLt
  have valid : ((Draw.divide i.val x).2.setWidth 112).toNat < newNX i.val := by
    rw [BitVec.toNat_setWidth, (Draw.divide_eq i.isLt x).2,
      Nat.mod_eq_of_lt ((Nat.mod_lt x.toNat n).trans size)]
    exact Nat.mod_lt _ n
  simp only [draw, Draw.decode, decode_eq i _ rfl _ valid]

#print axioms widths_eq
#print axioms target
#print axioms decode_eq
#print axioms draw_eq

end Alias29.U2752.Unrank
