# Closing an owner callback in the paired traversal

Keep the two first seeks a, b fixed. At states s, t carry

    Held a b s t :=
      OwnerInputs a s ∧ OwnerInputs b t ∧ highFrame a s ∧ highFrame b t ∧
      HasCounts s ∧ HasCounts t ∧ count t = count s ∧
      t[0x18f8] = s[0x18f8] ∧ pad s < 14 ∧
      s[0x100008] = a[0x100008] ∧ t[0x100008] = b[0x100008].

Front supplies Held at a, b by its two fresh counters and tables.
It also carries the initial OfferBase and matching position copies.
Between offers compose each side's two memory frames, table frame
and unchanged control cells. Count and refusal words are unchanged
on such a segment, so its credit is unchanged. On a callback
Done.frame instead gives the frames, Done.debit and Done.pad give
agreement after return, and creditResume bounds the new pad and cost.

At an offer require a paired inventory with both roots occupied on
the physical side, equal x17, x18, pass and twins. The physical
inventory implies Pair by Occupied.entry. Transfer Pair to the other
side by x17 and x18. Only the two occupied labels are needed for the
query. The six words are determined by the two coordinates, both
low and high limbs of those labels and the shared root pointers.
The remaining words are zero. The two stored targets agree by
OwnerInputs at 0x18f0 and the original OfferBase. Equal pass and
twins give the same veto. This yields OfferAgreement without assuming
equality of pointers lower in the tree.

Each side has the correct callback PC, control register, stack and
saved link. Assume positive count on the physical side. Transfer
positivity by count equality, and take each decoder table from its
own HasCounts. The resulting Ready proofs and the two moved OfferAt
facts allow OfferAgreement.step.

Use the following two local premises for the callback rule.

* On actual paired selection, each side provides its own Linked,
  MenuLinks, Siblings and menuBounds at its observed path. Combine
  these reads with Done, Pair and the two selected return registers,
  and use Front.typed with Launch and the initial HT0 bank.
* On actual paired resume, continue at the same residual budgets plus
  the new credits. Supply Held at the new states, equal PC, equal
  restored packet position, and a strict slot decrease. Equal PC
  follows by the shared pass and Resume.pc. Resume.pos copies the
  position from the saved control word, whose two original values
  agree by InitialPair.position. The full Done and Resume witnesses
  remain available for inventory transport.

Then both terminal cases and the continuing case give pairBudget at
the offer with the original credits. The only recursion premise is
at the strictly smaller slot count. The read premise is conditional
on the selected endpoints so a discarded pair need not provide
opening data.
