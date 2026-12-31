# Focused rows via a common slot assignment

Use a1238fcfea for SignLogCapNondraw2752, SignLogOwnerModel2752
and SignLogCapChildNamedPrepared2752. This discharges the
named-packet interface given the port equation in FocusedOrders2752
(db9123ef9). The traversal from an isolated search state is separate.

## 1. Region extensionality

In the namespace and opens of TreeModel.phys_spec the target is

```lean
theorem evalPhys_region [DecidableEq Q] (T : TreeModel Q V)
    (z y : Q → Ans) (same : ∀ q ∈ T.region, z q = y q) :
    T.evalPhys z = T.evalPhys y
```

Take ω = (coupleEquiv T.causal (z, fun _ => (0 : Ans))).2.
Use coupleEquiv_fresh T.causal z (fun _ => (0 : Ans)) to
obtain F, the last premise of T.coupled_eq z ω. At t,q with
freshness H, use (F t q H).trans (same q (T.in_region t ω q H.1)).
This is the corresponding premise at y with the **same** ω.
Compose the equality at z with the reverse equality at y.
This includes none, and no hypothesis on the list or the
outcome of any duplicate test is needed.

## 2. Extending the focused reads

Use the opens of OwnerEntry.ofNamed and additionally open
Uniform2752.GiveUp.LogRows.Orders.OwnerModel and FixedTree.
Here sizes is the width proof used in fixed.

```lean
theorem focused_rows {Q : Type} [DecidableEq Q]
    {p : Place} {g : Hash} {t : MachineState}
    (bank : Inputs) (e : Atom ↪ Q) (z : Q → Ans)
    (hp : (t.getMem 4320).toNat = Keys.pos p)
    (sel : Selectors t) (got : AtLoad (height p) t bank)
    (read : ∀ i : Ports (height p).count,
      let a := number (sizes (height p)) bank i
      g (a.query p) = z (e a)) :
    ∃ y : Q → Ans,
      Agrees p g (y ∘ e) ∧
      RowModel (height p) g t (t.getMem 4320)
        (heap (height p) bank e) y ∧
      (fixed (height p) bank e).left.evalPhys y =
        (fixed (height p) bank e).left.evalPhys z ∧
      (fixed (height p) bank e).right.evalPhys y =
        (fixed (height p) bank e).right.evalPhys z
```

Classically, for q in the range of e choose its preimage a and
return g (a.query p). Else return z q. Call this function y.
At e a the positive test holds with witness a and the chosen
preimage equals a by e.injective. This proves Agrees at every
atom, including the discarded example of FocusedOrders2752.
Use FixedTree.rows on NamedCalls.merges agree _ _ hp e y
(fun _ => rfl) and NamedCalls.atTips agree hp sel got.

Write B for number (sizes (height p)) bank and E for B.trans e.
For any i, y (E i) = g ((B i).query p) = z (E i) by the
extension and read. For the left tree apply §1. Its region is
contained in the range of lhs E by the inside field of
((ownerKit (height p).count).build (lhs E)). On a witness j
use the preceding identity at Sum.inl j. For the right tree
use rhs E and Sum.inr j. These are exactly the two builds in
model, so no induction on a physical run is needed.

## 3. Passing the original order to the traversal

Let M = fixed (height p) bank e. By unfolding RootModel.rawPhys
and rewriting the last two conclusions, M.rawPhys y = M.rawPhys z.
Consequently M.rootOf y = M.rootOf z and M.ovfOf y ↔ M.ovfOf z
by rootFromRaw and ovfFromRaw. Rewrite Good, absence of overflow
and the ordered list using these equalities. For the side
equations at y use FixedTree.leftSide and rightSide, splitting
the corresponding evaluation and rewriting List.map_id as in
OwnerEntry.ofFixed. Keep y throughout the heap proof. Unused
nodes of the heap need no agreement at z.

Specialize bank to the constant zero pair for FocusedOrders2752.
The response equation remains the one for the original draw,
since the machine hash g never changed. In particular y is a
proof witness inside the pointwise implication. It is never
substituted into the population or the event estimate. This
argument supplies neither OwnerEntry nor Typed for an isolated
state and needs the indicated position, selector and load facts
at the state used for RowModel.
