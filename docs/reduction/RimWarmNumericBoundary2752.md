# Warm evaluator values across the incoming links

The matched source graph still reaches ShiftRow through ShiftFused
and ShiftRoll through ShiftAdd and ShiftZero. These are numeric
clients of a shared proof supplier. They can keep the exact integer
functions while importing less of the proof.

- The fused last row uses rowWeight and rowPrice. Their definitions
  are unchanged. rowScale and rowPriceEq prove the rational
  correspondence for the terminal proof and stay in ShiftRow.
- The additive recurrence uses rollUnit, rollFee and earlyFee.
  The induction for plusRoll uses the same successor formula and the
  same plusAdvance equation. It does not use rollEq or earlyEq.
  Keep the rational correspondence in ShiftRoll and move the three
  numeric definitions to a separate value file.
- ShiftZero proves that the initial empty ticket term is zero from
  the integral-code definition, its occupancy factors and the finite
  orientation sum. It uses none of the roll functions. It can import
  ShiftPrefix directly. ShiftZeroRow still uses the formula for
  advanceFee, so give it an explicit ShiftCharge import.

Values moved to the new files have the same full declaration names
and definitions. The legacy proof files re-export them. ShiftDeck
now names both correspondence proofs explicitly, and ShiftDeckValue
uses only the value files. This makes the accounting split visible to
a paired package test. It does not yet replace the still selected
naturalChecked supplier or claim the size of a wider cut.
