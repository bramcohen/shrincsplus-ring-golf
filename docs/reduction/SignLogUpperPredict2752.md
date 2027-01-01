# HT order via an invariant on the deterministic traversal

The A5r upper machine must provide Offers.OrderedAfter at the request.
The costed search and the mathematical order can use one copy of
Traverse.succ. Work in Alias29.U2752.LogHeap.Logical.Upper. Open Traverse
and the lower callback definitions. A is an invariant with a list of
remaining offers. Ledger values do not constrain its construction.

```lean
structure Predicts {ι : Type} (l : Layer) (I : Inputs) (h : Hash) (o : MachineState)
    (f : ι → Ans) (A : Config → List ι → Prop) : Prop where
  step : ∀ c s x xs, Live l I c s → c.phase ≠ .stopped → A c (x::xs) →
    A (succ l I h c) (x::xs)
  root : ∀ c x xs, A c (x::xs) → c.phase = .stopped → c.H.active = 1
  emit : ∀ c x xs t, A c (x::xs) → c.phase = .stopped →
    RootHit l I c.H t → Preserved o t →
    c.H.veto = false ∧ h (query (parent l) t) = f x ∧ A ⟨c.H,.seek,L₀⟩ xs
```

Take the initial configuration at the first tip, active = cut l, all
frames empty, phase tip, ledger L₀. Its shape is obtained by descending
from shape_zero at powers of two while the index is below cut. The
inductive step doubles the active index since STEP = CUR = 0. There
is room at each nonroot index by cap_pos. Apply start_real to the Ready
part of First. Realizes ignores the active index, and First gives the
frame and PC of this tip. Its links are empty. The other allowed entry
is the root seek with active = 1 and zero ledger after each callback.

## Price at either entry

Use integer energy E(c) = c.L.steps + kappa l c + 26 freeSlots(l,c.H).
By cost_step and free_mono, E does not increase on a live step unless
the successor is stopped away from the root. Predicts.step and root
exclude precisely this exception on a nonempty remaining list. At entry
the energy is at most potential(l,c.H) + 76, since the depth correction
is nonpositive and chi is zero at a tip and at most 76 at seek. At a
stopped root it equals c.L.steps + potential(l,c.H) + 18. Thus any
one such traversal costs at most the drop of potential plus 58.

Use detPhases.run to find the first stopping index. Propagate A, Links
and the energy bound to it using DetPhases.reach. Apply frame_prefix
at that exact index to obtain the actual endpoint, preservation, prefix
and step count. Live gives RootHit there, since active = 1. This works
also at the initial tip, with no backward reconstruction of a seek PC.

## Ordered invariant

Carry the fixed origin o, preserved words from o, the saved tree number,
a live entry with links and A, and remaining credit at least
potential(l,c.H) + 59 times the remaining list length. Require the target
word in o to have value carry.val. From the endpoint above take RootHit.jump
at cost one. This preserves registers and memory. Transfer follows from
the two Realizes witnesses and StepFrame, and pad is unchanged. The Stop
path is supplied by trail_of_links, transported across the jump. Veto
is false by RootHit.veto_iff and emit. The equality of the offer query
uses query_congr. Preserved at the target word supplies the carry.

Every Again preserves the origin words by kept and restores AtSeek
by again_seek using the saved tree number. The tree word at 0xb2008
is also preserved by the callback frame. Use the very same logical heap,
the shape in RootHit, the links just proved and the tail invariant in
emit. Allocate potential of this heap plus 59 times the tail length
to the continuation. This pays exactly the traversal inequality above
and the one jump. The callback itself is paid separately by ordered_win.

At First the potential equals that of H₀, because the frame function
is unchanged. For any list with length at most credit l, initial_search_room
therefore implies the OrderedAfter budget. In particular fits_credit
applies for the proposed model order, including short enlarged lists.
An empty remaining list requires no last search. This reduction leaves
the logical prediction proof, the fixed input and target, and the entry
from launch. It does not assume traversals of earlier candidate attempts.
