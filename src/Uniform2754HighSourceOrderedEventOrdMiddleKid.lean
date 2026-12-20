import Uniform2754HighSourceOrderedEventOrdChainCoord
/-!
The middle site between the two root kids is a kid of the parent `p + 1025`.  DRAFT, UNTESTED (not built).  No `sorry`.  Additive, new names; imports only OrdChainCoord (`cc`, `cc_step`).
Root kids of the parent `p` sit at `cc (step p false) = 2 cc p` and `cc (step p true) = 2 cc p - 2`.  For a site `x` with `cc x = cc p + 1025` (half a cycle away, `2 * 1025 = 1`):
* `middle_kid_low`  : `cc (step x true) = cc (step p false) - 1`,
* `middle_kid_high` : `cc (step x true) = cc (step p true) + 1`  (so the high kid of `x` is the SITE BETWEEN the two root kids: shapes (a) and (b), the middle site is a kid),
* `side_kid`        : `cc (step x false) = cc (step p false) + 1`  (the low kid of `x` is adjacent above the upper root kid).
Since `1025` lies in `1023 .. 1026`, such an `x` is in the parent window `As = p + 1023..1026`: a run that reaches `p + 1025` gives the credit.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
noncomputable section

theorem middle_kid_low (p x : Site) (hx : cc x = cc p + 1025) :
    cc (step x true) = cc (step p false) - 1 := by
  have h0 : (2049 : ZMod 2049) = 0 := by simpa using ZMod.natCast_self 2049
  rw [cc_step, cc_step]
  simp only [Bool.toNat_false, Bool.toNat_true, Nat.cast_zero, Nat.cast_one]
  linear_combination 2 * hx + h0

theorem middle_kid_high (p x : Site) (hx : cc x = cc p + 1025) :
    cc (step x true) = cc (step p true) + 1 := by
  have h0 : (2049 : ZMod 2049) = 0 := by simpa using ZMod.natCast_self 2049
  rw [cc_step, cc_step]
  simp only [Bool.toNat_false, Bool.toNat_true, Nat.cast_zero, Nat.cast_one]
  linear_combination 2 * hx + h0

theorem side_kid (p x : Site) (hx : cc x = cc p + 1025) :
    cc (step x false) = cc (step p false) + 1 := by
  have h0 : (2049 : ZMod 2049) = 0 := by simpa using ZMod.natCast_self 2049
  rw [cc_step, cc_step]
  simp only [Bool.toNat_false, Bool.toNat_true, Nat.cast_zero, Nat.cast_one]
  linear_combination 2 * hx + h0

#print axioms middle_kid_low
#print axioms middle_kid_high
#print axioms side_kid

end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
