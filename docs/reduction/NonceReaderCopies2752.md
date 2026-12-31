# Copied label reads and independent marks

At 5deaed550 the claim in ReaderOwnerSlots2752

~~~lean
theorem copyMenu (h : Height) (cp : KeptCopy a b) : MenuData h a b
~~~

is false. Take a = b with a.getMem 5120 = 8. Both frames hold
by reflexivity. The low byte of 8 is 8, so the required bound on
MenuMiss.degree b 0 fails. Moreover, in ReaderOwnerQuarterFill2752
and ReaderOwnerHalfChain2752 the two legal capture degrees need
not coincide. For a concrete MenuData take empty label and high
regions on both machines, word 5120 equal to 1 on the first
machine and 2 on the second. The second degree at index zero is
2 and its degree at index one is zero. Both meet the bound. The
first degree at index zero is 1.

## Exact use in History.quarterRead

Use the separate-bank proof of NonceMixedSeek2752 with the
following lemma in A5.

~~~lean
theorem loadsOfLabels (h : Height) (labels : SameLabels h.value.toNat s t)
    (ho : o < h.count) (hi : i < 2) (hj : j < 2) :
    load t (row o i j) = load s (row o i j) ∧
    load t (row o i j + 32) = load s (row o i j + 32)
~~~

The body of MenuData.loads already proves this using only labels.
Keep that interface by specializing to its labels field. For
MixedData.loads specialize twice on the two banks. For copyMenu
replace the conclusion by SameLabels h.value.toNat a b and name
the result copyLabels. Apply SameLabels.move to reflexive labels
with identity and cp. In quarterRead apply loadsOfLabels directly.
The distinct copyDegrees equation at the birth uses only the
preserved word at 5120, so it remains valid.

## Single answer function with distinct captures

In the original one-hash wrappers retain the two arm loads or
the two paired roots in their original order. By Chain.sameRoot
the two walks end at equal roots for their respective degrees.
Bound each right call directly by data.degrees. Keep its own
Done proof, then use Paired.fillAcross with both smallSpec proofs.
The birth and old-cell transport use only the left call. This is
the one-hash specialization of ReaderPhysicalCold2752. The
two-hash versions instead use mixedArm and mixedHalfCall.
