import RetainCookPolicy2752
import Uniform2754ChainRadiusProofJointShiftBack

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.PackedRow.MenuDP.RearCook2752
open Reentry.Partial.Flex
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

structure Scaled (C : Finset Wide.Ticket) (w : ℕ) (f : WarmDemand2752.Level) : Prop where
  a : PhysicalSum.ChainRim.menu C lateUnit false * 1024 = f.a
  b : PhysicalSum.ChainRim.menu C lateUnit true * 1024 = f.b
  c : PhysicalSum.ChainRim.fresh C w false * 1024 = f.c
  e : PhysicalSum.ChainRim.fresh C w true * 1024 = f.e

private theorem ceilExact {z s : ℚ} {n : ℕ} (hs : 0 < s) (h : z*s = n) :
    ⌈|z| * s⌉₊ = n := by
  rw [← abs_of_pos hs, ← abs_mul, h, abs_of_nonneg (Nat.cast_nonneg n)]
  simp

private theorem ceilMax {a b s : ℚ} {m n : ℕ} (hs : 0 < s) (ha : a*s = m)
    (hb : b*s = n) (p : ℕ) :
    ⌈|max a (p*b)| * s⌉₊ = max m (p*n) := by
  apply ceilExact hs
  rw [max_mul_of_nonneg _ _ hs.le, ha, mul_assoc, hb]
  push_cast
  <;> rfl

private theorem scaledFresh {z : ℚ} {n : ℕ} (h : z * 1024 = n) :
    z / 2048 * (1024*2048) = n := by
  rw [← h]
  ring

theorem scaledPair {C : Finset Wide.Ticket} {w : ℕ} {f : WarmDemand2752.Level}
    (ok : Scaled C w f) (p n : ℕ) :
    cif (endPair w (if n = 0 then 12 else p) C) = fieldsAt ⟨p,true⟩ f n := by
  let k := if n = 0 then 12 else p
  simp only [cif, endPair, padded, fieldsAt, true_and]
  rw [ceilMax (by norm_num) ok.a ok.b k, ceilExact (by norm_num) ok.b,
    ceilMax (by norm_num) (scaledFresh ok.c) (scaledFresh ok.e) k,
    ceilExact (by norm_num) (scaledFresh ok.e)]

theorem lowPush {C : Finset Wide.Ticket} {f : WarmDemand2752.Level}
    (ne : C.Nonempty) (ok : Scaled C 2 f) (q : ℕ) (big : Bool) :
    lateI q big C = WarmRep2752.Inc ⟨if big then bigReserve q else 104,true⟩ f := by
  rw [lateI, if_pos ne, ← push_eq]
  exact congrArg push (funext fun n => scaledPair ok _ n)

theorem highPush {C : Finset Wide.Ticket} {f : WarmDemand2752.Level}
    (ne : C.Nonempty) (ok : Scaled C 4 f) (q : ℕ) (big : Bool) :
    Shift.lateI4 q big C = WarmRep2752.Inc ⟨if big then bigReserve q else 104,true⟩ f := by
  rw [Shift.lateI4, if_pos ne, ← push_eq]
  exact congrArg push (funext fun n => scaledPair ok _ n)

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.PackedRow.MenuDP.RearCook2752
