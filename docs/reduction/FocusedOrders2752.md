# First pass on the focused owner row

Use ReaderNormalizedStart2752 §§1–2 at b4e60d4d9 and the Orders
files at 230eb322a. Here is the adapter to ownerOfOrders, with
the physical traversal premise stated separately. In particular
the successful endpoint need not yet be a typed writer.

## Split before focusing

For the installed D use one q h = PopulationScope.bank a Q
(Bank.included h). Thus all one-block queries are already present.
Take the carry of Uniform2752ReaderCarryLog, start at the fixed
isolatedStart witness b for p and that carry value, and set rho
in ReaderOwnerLayout2752.Basis to the identity. The high law
is ownerCarry_hi, and exterior is reflexive. Normalization is
already in the random row, so rho makes no further change.

Use Header D 0 p (digit p 0) (upperDigits p 0). The digit is
below 512 and the remaining digits are bounded by the product
of their radices, below 2^64. The address equation is decode
at zero and the inclusion follows from one. With this hdr set

    c = A.carry p x
    sp = drawSplit (A.draws hdr x)
    e = A.cells hdr one x
    w = (height p).count
    load j = (0,0)
    B = number hw load
    M = model w (B.trans e)

Here hw is the three-way height split for widths 16,32,64.
For a replacement v put z = (sp.equiv v).1 and let f be the
unfocused A.read of the installed table. On the leaf it reads v
by freshness and identity rho. Off the leaf it is zero.
By nb_install this is the corresponding extend. The hash for
the decision is g q = if E p q then f q else 0.

## Scope of the read equation

The proposed replacement of f by g for **every** Atom in
Basis.atom_read is false. Take a ring atom with row 1, site 0,
degree 7, nonce 0 and operands 1,0. Choose v constantly one.
The atom has the leaf address by Atom.row, and f returns one.
Its first byte is 231, its degree and row fail the low ring
test, and it does not have the zero pair of the canonical
quarter. Packet injectivity excludes a different encoding of
the same atom. Therefore g returns zero.

Instead use the following two equations.

    ∀ i : Ports w, g ((B i).query p) = z (e (B i))
    response p g = fun j => BitVec.ofFin ((sp.equiv v).2 j)

For the first apply atom_read to f and check E on the image of
B. For tip and merge, reuse the calculations in tipFields and
mergeFields to get residues 1280 and 1536
modulo 65536 and hence modulo 4096. The first word differs
from 3. Atom.row supplies both the exact row and the implication
required by permitted. For a half pair the row is zero, and
every unary continuation from Named.finish has degree below
seven. For a quarter input the two operands are zero by load.
Use Named.span for the site bound, inducting only to retain
the zero operand property. The interval at subtreeAt k j is

    [j × 2^(k+2), (j+1) × 2^(k+2)).

At zero the two halves give exactly 4j through 4j+3. At a
successor the two child intervals abut and the added merge
has no quarter. At numberAt use j = 0,1 and k = 3,4,5
respectively, so the upper bound is 4w. Thus the Fin 256
index is siteIndex of a genuine site by Fin.ext. Pair it with
the Fin 5 nonce in ReaderPMQuarter2752.packets. The packed
position is the same by the digit expansion. This proves E
on all ports. For the second equation each header packet is
a one-block query of low byte 4. Header.member gives the leaf
row, hence permission. Apply Basis.draw_response unchanged.

## A return lemma without a writer premise

In the namespace and opens of SignLogOwnerFirstPass2752 take
Back from Stores.OwnerOffer.Callback and Ready and Ready.execute
from SignLogOwnerOrdered2752.

```lean
theorem return_of_order {ι : Type} {h : Hash} {l : Tree}
    {c : Fin (newCT 0)} {f : ι → Ans} {xs : List ι} {s : MachineState}
    (I : MachineState → List ι → Prop)
    (step : ∀ v x ys, I v (x::ys) → pad v < 14 →
      (x::ys).length ≤ slots v → Wins c f (x::ys) v →
      ∃ u i, Prefix image h ownerStop v u i ∧
        pad u = pad v ∧ slots u = slots v ∧ Ready l u ∧
        (u.getMem 0x18f0).toNat = c.val ∧ h (query u) = f x ∧
        (status u (h (query u)) = 1 → ¬ Veto u) ∧
        ∀ t, Done l u t (h (query u)) → Resume l u t → I t ys)
    (init : I s xs) (small : pad s < 14)
    (size : xs.length ≤ slots s) (win : Wins c f xs s) :
    ∃ t n, Prefix image h ownerStop s t n ∧ Back l t 1
```

Induct on xs generalizing s. The empty case contradicts win by
reducing lost. For a cons use step. Rewrite Wins using equality
of pad, and transport size by equality of slots. Apply
Ready.execute with the carry, small pad, answer and transported
win. This yields the callback prefix and Done. Apply winning
in SignLogOwnerGate2752 with those facts, safe and size. In the
continuing arm its four outputs are Resume, remaining length
bound, small pad and tail Wins. Apply the last field of step
to the actual Done and Resume, invoke the induction hypothesis,
and concatenate the three prefixes. In the successful arm use
Done.selected_iff to obtain status one and absence of veto.
Split Done.exit. Stop has status four, last and resume have
status zero, veto contradicts safety, and select gives Back
directly. Concatenate the two prefixes.

## Matching the physical order

Take M.rootOf z and M.ovfOf z together. The model_short theorem
in ReaderOwnerPrepared2752 applies directly to B.trans e. The
overflow predicate is on the **untruncated** root children.
It excludes 257 members of a single tag on either side. Do
not charge this event again. Only the old reference length
722181 is priced. In SignLogOrders2752 order is the take of
1150000 from the width 12250 enumeration. Its length may be
strictly smaller than 1150000. Good ensures size at the priced
prefix and unique on the whole order. ownerOfOrders already uses
failed_take in the direction from failure on the longer order
to failure on the shorter prefix. Its run premise therefore
gives Wins on the whole order at pad zero. The initial slots
bound follows from length_take and FreshCounters.amount.

For applying R3oOwner2752 §3 use the two read equations above.
Every model evaluation consults only the ports of B, by induction
on the kit, including the initial Fin 5 values and all unary
inputs. Good rules out rawPhys none since then both children
are empty. Invert the successful evaluations. The zero-bit
square enumerates (j,k) at j²+k for k<j and (k,j) at j²+j+k
for k≤j. The intervals are consecutive and end at (j+1)².
Consequently equal tip operands force equal indices by Nodup
of the half lists and this inverse. The ROM comparison and
decoder identities of R3oOwner §3 apply at the zero loads.
Induct through the merges with the old thresholds 9667, 2319,
1183 then unchanged thresholds. Equal child lists give the
same stopStep, partners, truncation and port reads. Only after
comparing both raw children apply rootFromRaw and ovfFromRaw.

For step use the installed prefix invariant of ReaderIssueBuckets2752
§3 on **these** successful lists. The cursor denotes the next
unconsumed matching pair. Maintain at each node the produced
prefix, physical starts and end pointers, cache contents at live
indices, and at the indexed children the ordered tag subsequences.
For a half-step adding the j-th left value scan the earlier right
indices below j. For the right value scan the left indices through
j. Stop at the first exhausted requested child, as encoded by
stopStep. A requested insertion has fewer than 256 previous
same-tag entries by the full overflow test. A repetition would
contradict Nodup. Thus neither insertion stop fires, and the
matching scan follows precisely the filtered opposite prefix.
No opposite insertion occurs during that scan. A resume restores
the saved successor, so no pair is reissued. Lower productions
recurse on strictly smaller height and intervening empty strips
decrease the number of strips left. A nonempty residual order
guarantees a next matching pair. Counter and pad are unchanged
until its callback. The no-twin invariant from the lower lists
excludes Veto. Keep the current pad in the invariant, never
equality to the original pad across resumes. For cache preservation
use the rebasing in AuditSignerCuts2752 at c77d18720.

This specialization still requires the physical prefix and
resumption lemmas for the isolated seek, including the Ready
table and register fields. The unrestricted Typed conclusion
of the old Prepared interface is neither assumed nor needed.
For the actual owner tree l its link is the resume address for
the chosen height. Thus Back l t 1 supplies TreeExit and register
one. Apply at_return to the resulting prefix from b and use
nb_install and reflexivity of the place equality for exitOne.
This completes the adapter conditional on the stated traversal.
