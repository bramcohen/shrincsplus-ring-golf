import Uniform2752ScreenedCore
set_option autoImplicit false

/-! UNTESTED port of `Uniform2754ScreenedWide` (low cap 5000).  The original goes through `flexible`
(Uniform2754Ledger, which rests on `Policy.mixed`/`checkedSizes17/18` at the 2,754 sheet).  The 2,752 version of
`flexible` is not available, so it is a field of `FlexSheet`: base prices `P0 L0 D0 V0` (2510, 3089, 1136, 86), base room
`R0` (140833386/10^5), slacks (332225862/10^5, 1876999989999/10^9).  Sheet-supplied; nothing computed here.
Prices caps `pCap`/`vCap` replace 2787/109. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ledger2752.ClosedHigh
open Contacts PhysicalRanks Paths RateAudit Batch _root_.Alias29
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 24000

structure FlexSheet (S : Sheet) where
  P0 : ℚ
  L0 : ℚ
  D0 : ℚ
  V0 : ℚ
  R0 : ℚ
  lowSlack : ℚ
  highSlack : ℚ
  pCap : ℚ
  vCap : ℚ
  flexible : ∀ {a b c e : ℚ}, Prices S (P0 + a) (L0 + b) (D0 + c) (V0 + e) →
    a + b ≤ lowSlack → c + e ≤ highSlack → Fits S (R0 - (a + b + c + e))

theorem screenedFitsWide (S : Sheet) (hs : 0 ≤ S.scale) (X : FlexSheet S) {Low : Prop} {lo hi : ℚ}
    (h : Screened S Low lo hi)
    (paired : charge S (smallBill pairedRate) ≤ X.pCap)
    (both : charge S (largeBill (during bothRate)) ≤ X.vCap)
    (low : (X.pCap - X.P0) + (S.scale * lo - X.L0) ≤ X.lowSlack)
    (high : (S.scale * hi - X.D0) + (X.vCap - X.V0) ≤ X.highSlack) :
    Fits S (X.R0 - ((X.pCap - X.P0) + (S.scale * lo - X.L0) + (S.scale * hi - X.D0) + (X.vCap - X.V0))) := by
  refine X.flexible (a := X.pCap - X.P0) (b := S.scale * lo - X.L0) (c := S.scale * hi - X.D0)
    (e := X.vCap - X.V0) ?_ low high
  have t := screenedPricesAt S hs h paired both
  rw [show X.P0 + (X.pCap - X.P0) = X.pCap by ring, show X.L0 + (S.scale * lo - X.L0) = S.scale * lo by ring,
    show X.D0 + (S.scale * hi - X.D0) = S.scale * hi by ring, show X.V0 + (X.vCap - X.V0) = X.vCap by ring]
  exact t

#print axioms screenedFitsWide
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ledger2752.ClosedHigh
