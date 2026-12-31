# One-lane ordered packet and restart

This specializes ReaderPhysicalFocusedBucket2752 at 081bb078c
to a single state and relates the selected cursor to Orders.pack.
Use the declarations of SignLogA5BucketState2752 with those of
SignLogCapPacket2752 at d6e732d35. This handles the interior of
a nonempty strip, including all repeated resumes. It starts
after the higher supplier has fixed the opposite chain in order.

## Diagonal input

Given inv : Inventory d s c, form

    PairedInventory d c s s :=
      ⟨inv,inv,fun _ _ _ => rfl,
        ⟨fun _ _ => rfl,fun _ _ => rfl⟩⟩.

The two functions are CommonRecords.label and child. Thus for
BucketState d c s s ps q it suffices to supply a single Lane d s,
a Chain s (selected s) ps q, Occupied at x20 and at every pointer
in ps, and count s ≠ 0. Duplicate the lane and chain and take
rfl for source, step and twins. The construction does not infer
that x26 is zero. Retain that extra equality, HasCounts and
OfferAt a s along with the target at 0x18f0.

## Head of the order

Define Carries s w L for an Orders.Label L by

    s.getMem w = BitVec.ofNat 64 L.val
    s.getMem (w+8) = BitVec.ofNat 64 (L.val / 2^64).

Suppose ps = p::xs. Take X at s.getReg .x20 and Y at p with
Carries. Define P to be (X,Y) if s.getReg .x14 = 0 and
(Y,X) otherwise. For b = atOffer d u at the callback of
FocusedBucket the required equation is

    Stores.OwnerOffer.query b =
      OfferClass.packet 0 (digit a 0) (upperDigits a 0)
        (payload (Orders.pack P)).

Here is the full order check. By scan.out.next p xs rfl,
u.getReg .x16 = p+32. Cancel 32 in orderedLeft and orderedRight.
Use scan.out.left.regs outside scratch at x14 and x20 to
rewrite both other registers to s. The updates in arranged
set x17 and x18 in precisely that order and change no memory.
Both input pointers satisfy Stores.OwnerOffer.Entry by
Occupied.entry inv. Their lower bound is 0x104000 and their
upper bound plus 32 is at most 0x800000. Thus neither the
pointer nor its offset eight equals 0x101058, with no wrap.
Apply OffCursor from scan.out.off to the four reads, then
split on x14. This proves OfferWire.Limbs b P.

Use the **body** of OfferWire.owner after payload_pack. At
indices 2 through 5 use these Limbs fields, and from 6 onward
use reflexivity. At 4328 and 4320 use OffCursor and OfferAt.
For word zero use the shift and low-four computation of
OfferAt.allowed and BitVec.eq_of_toNat_eq. For word one use
toNat_ushiftRight and divide the packed position by 512 as
in the second branch of OfferAt.allowed. The result equals
upperDigits a 0, with the modulus removed by upper_bound.
No other digits are read. In particular do not assume the
entire FieldsAt on the synthetic reset. Apply g to the
packet equality and unfold response to obtain

    g (Stores.OwnerOffer.query b) = response a g (Orders.pack P).

The Lane.bit equation gives x14 = side (field s 24), and
side masks with one. Consequently a newly supplied left label
at an even step is first, and the previously stored left
partner at an odd step is first. There is no sorting by
label value and no choice by inverting wire.

## Re-establish the diagonal state after a resume

Let z be the callback response and i its actual resumed state.
Use restart on the left as in FocusedBucket, retaining the
witness e : Restart d s i p xs q. Put s' = reload d i.
The next scan has all the needed inputs without running the
callback again.

* By callbackHeap and definitional equality of memory under
  atOffer and reload, obtain H : HeapKept u s'. Thus
  H.inventory scan.frames.left gives Inventory d s' c.
  The first projection of e.lane gives the lane and the
  second the tail Chain. By e.source the supplier is unchanged.
  For its occupancy rewrite by e.source and apply keepOccupied
  with H and cursorLive for the scan. For each tail pointer
  apply keepOccupied with H to scan.live on its membership in
  p::xs. Use resumedPositive at the actual Done and Resume,
  since reload leaves count unchanged. Rebuild the diagonal
  input by the first paragraph.
* Each Carries equation at a supplier or tail pointer transports
  by OffCursor and H at the same two bounded addresses as before.
  The equalities e.step and e.twins keep the parity and zero
  twin word at reload. The first identifies the next Lane.bit
  with the old bit. Nothing here asserts the pad is unchanged
  through Done.
* For the two header words and target use OffCursor, followed
  by Preserved.callback on Done.frame and its low field.
  Use the tables field of the same preservation and counts to
  move HasCounts from b. The reload is register-only. Credit
  and pad for the next call come from winning at this callback
  and unchanged memory under reload.

Therefore if the chain is annotated by Forall₂ Carries with
the ordered opposite labels (using the state as the fixed
argument), its tail has the corresponding annotation at s'.
Induction on the chain consumes exactly the list mapped by
the oriented pair rule up to selection or exhaustion, with
the pending order truncated separately by the slot allowance.
At an empty chain this argument hands back the empty scan
state. Advancing the strip and relating the next child
production to the list model remain separate obligations.
