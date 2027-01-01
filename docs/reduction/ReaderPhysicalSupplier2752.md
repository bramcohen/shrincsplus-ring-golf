# Physical reader menu from a retained cache

## Slot projection

Use the places, rows and label convention of ReaderPhysicalPlaces2752
section 4. In the Installed namespace, let a slot s have key
(position,row,site,degree). The finite bounds are row < 2, site < 256
and degree < 8. Half degree zero is fixed. Take the variable type V to
be an option of the subtype of bounded variable slots. None is the
dummy. Each active variable slot uses its own name across runs, even
when the physical index selected by the owner changes.

A cache C supplies the physical success bit at each place, and the list
of examined labels at each slot, one entry per distinct examined index.
Keep duplicate labels at different indices. Activity is success and
duplicate freedom at every variable slot of that place. A slot is live
when its position is the widened packed position of an active place.
The position injection makes this place unique. The cache also reads
the selected label (an option) and the projected hidden predicate.
A pick is retained only if the slot is live, variable, and its label
is present. Use zero, empty exclusion and false hidden for the dummy
and unselected slots.

For each s use the subtype of labels in the list as candidate indices.
On an active variable slot this identifies exactly the distinct examined
indices because the list is duplicate free. Read the unary and ordered
binary request lists as tuples of these indices and their full replies.
For repeated tuples use a common reply function, so repeats are harmless.
Suppress pairs unless both selected names exist. At each retained pair
the selected quarter zeros exist, so this filter is the identity there.

The precise target for the first module is

```lean
def Cache.examined (c : Cache) : Physical.Examined Var
theorem Cache.source_eq (c : Cache) (s : Physical.Slot) (i : c.Idx s) :
    Physical.sourceLabel c.value (c.source s i) = i.val
```

Use a variable exactly when the selected name exists and its value
equals the candidate label. Otherwise use that label as a constant.
Thus source_eq holds by cases and implies injectivity by subtype
extensionality. For a selected name, its exclusion set is the examined
labels at its slot unequal to its value. Each fixed source belongs to
this set by the failed equality test. The selected value avoids the
set tautologically. A variable can only name that slot's selection.
The two reply laws follow by projecting membership in each mapped
list. These proofs construct all fields of Examined.

## Locality interface agreed with the nonce consumer

Build visits and the installed menu from this same cache. At equal
base the static profile and cap agree. Off a place p require equality
of the physical success bits and of the label lists, selected labels
and projected hidden tests at each position z different from p.
Then activity agrees there by the definition. For a slot with the
position of z, rewrite liveness using position injection. The pick
test now agrees. For a missing pick both observations use the dummy.
For a present pick both name the same slot, hence give equal values,
exclusions and functions on histories. This is exactly equality of
slotInfo. No equality of request or reply lists is needed.

Combine these conclusions with point2752 and W22's UpperMatch to
prove MenuMatch for the two supplied menus. Apply this at the two
inverse-link indices of SignedRow.cacheMenu to prove SignedRow.CacheLocal
in Uniform2752NonceCacheLocal, and use SignedRow.menuOfCache for a
usable population. Equal hashes alone do not suffice for arbitrary
input menus. At a fixed hash change just the cap from constant zero to
constant one. Evaluating MenuMatch.cap at zero gives a contradiction.

The machine obligation is separate. Extract the lists and choices
from the retained execution, then show that the observations above
are functions of base and off-place reads. In particular an arbitrary
complete global scan prefix need not be preserved when a deleted
place changes the first success. Local reconstruction must use the
isolated place run with the same higher data.
