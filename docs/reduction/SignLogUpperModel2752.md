# A5r upper rows, fixed shortage sites

In Uniform2752.GiveUp.LogRows.Orders.UpperModel, index HT by k : Fin 3.
The row i : Fin 4 satisfies i.val = k.val + 1. Take widths and moduli
from JoinTails and use exactly the nondraw trees of SignLogCapNondraw2752.

```lean
def lim (n d : ℕ) := if n ≤ d then 2 ^ (d - n) else 0

def Cover (k : Fin 3) (T n : ℕ) (E : (Fin T → Ans) → Prop) : Prop :=
  ∃ F : (d : Fin 8) → List (Fixed k d T),
    (∀ d, (F d).length ≤ lim n d.val) ∧
    ∀ ω, E ω → ∃ d, ∃ x ∈ F d, x.short (fun t => lowBits 120 (ω t))

def Tracked {Q V : Type} (k : Fin 3) (n : ℕ) (M : TreeModel Q V) : Prop :=
  ∀ {T : ℕ} (e : Fin M.T ↪ Fin T), Cover k T n (fun ω => M.oldShort (ω ∘ e))

theorem root_upper {Q V : Type} {i : Fin 4} (k : Fin 3) (hi : i.val = k.val + 1)
    (M : RootModel Q V i) (L : Tracked k 1 M.left) (R : Tracked k 1 M.right) :
    Upper k M.rootOldShortSlot
```

A false event has empty lists. At depth n = d.val, prepend the fixed
site at d to the concatenated child lists at that depth, and concatenate
without prepending at every other depth j. For j below n all lists are
empty, at n only the new site occurs, and above n the two child budgets
sum to the parent budget by the successor law for powers. This covers
any event implying a shortage at that site or either child event.
At zero, filter Site by the list length at its first component, choosing
the indexed element at its second. Every member occurs since length
is at most 2^j. Apply slot_upper. Every list is fixed before reading ω.

For an internal charged join use old width widths[k,d], new capacity
at least this, both child old widths at least widths[k,d+1], and equality
modulo moduli[k,d] on low 120 bits of decoded words. For each outer
embedding compose both child embeddings into it. The parent site is
joinNodeFixedSite and joinNode_fixed_short gives precisely its shortage
on the first alternative of oldShort. At the root use the two mapped
old slot sets, disjoint by oldSlots_disjoint. Apply disc_length_eq_cntS
to both lists mapped by toLabel using slot_entry and label_mod_left/right.
The root modulus, old width and offer threshold equal moduli[k,0],
widths[k,1] and widths[k,0] by three evaluations. Thus the first
alternative of rootOldShortSlot implies shortage at this site too.

The all-agree bases use joinNode_mod_one_no_oldShort recursively on
equal full children. HT0 and HT2 form 64 from 8 by 8. HT1 forms 9
from 3 by 3 then 69 or 81 from 9 by 9. Its last eight depth-seven
nodes are already full 81, so supply empty lists there. The other
120 use the charged join on 69. No slots are added to short branches.
Above these bases take each row of widths and moduli in reverse depth
order. Only HT0 changes capacities. For its extra event use
unchanged_extraShort_empty at 1214, then joinNode_extraShort_owner
twice with b = 9, first m = 1214 and output 2540, then m = 2540
and output 11800. The two moduli are 512. This gives exactly extraHT
for each side in the ambient root slots.

Bound repeats by adding the two side bounds via card_union_le and
mapPairs_card_le. A side of T slots contributes at most T² by inclusion
in the full product. Summing per-node slots with multiplicities
1,2,4,... from depth one, the vectors for the three sides are

* 11800,2540,1214,448,293,129,74,64,8 giving 49112
* 9270,2283,1185,627,344,140,81,69,9,6 giving at most 52968
* 10988,2482,1237,458,293,135,105,64,16 giving 52580.

The last entries include both calls for double tips. The HT1 bound
uses the longer subtree at each depth-seven position. Hence even
2 times 65536² = 2^33 suffices. Apply capEvents_ht0 or capEvents_ht12.
As in SignLogOwnerModel2752, construction can take an embedding of
the sum of packet sites and build disjoint children by restriction.
The machine still has to realize those reads and the resulting order.

## Construction invariant

A shape records old and new caps, an upper bound on slots, extra profile,
and optionally a charged (k,n). Fits requires equality on caps, the slot
bound, and the extra Owner certificate at the new cap under every slot
embedding. For an uncharged shape it also requires absence of oldShort.
For a charged shape require Tracked and outDec = OwnerModel.labelDec.
Only the outputs feeding a charged join or root need this decoder.
Convert an uncharged all-agree join to a charged shape at any depth by
Cover.empty. Weaken the slot bound there to that of the longer branch.
For a join of two such shapes use the sum of the two bounds plus the
new cap. When changing the cap require modulus 512, so low-120 residue
agreement reduces to equality of the low nine bits.

A kit builds a fitting tree inside any embedding of its ports. Single
tips use Fin 8 and labelDec. Double tips use Fin c ⊕ (Fin c × Ans)
and the same decoder formula with 119 in place of 120. Second packets
retain the nonce at offset 33 in BOTH HT1 and HT2, as in the signer's
_tip. The verifier's LeafDispatch.Packet.again alone omits this field.
Without it, nonces 0 and 1 with identical first answers have equal
second packets, contradicting the required nonce recovery. With it,
the second packets recover both fields. For a join use the disjoint
sum of both child ports and Label × Label, exactly as for the owner.
