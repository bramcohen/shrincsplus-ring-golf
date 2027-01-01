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
    (bank : Uniform2752.GiveUp.LogRows.Orders.OwnerModel.Inputs) (e : Atom ↪ Q) (z : Q → Ans)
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

## 4. The isolated start supplies all three machine premises

Use the opens of OwnerBoot.selectors and §2 with OfferAt from
SignLogA5Offers2752 at 113930c70.

```lean
theorem isolated_fields {p : Place} {t : MachineState}
    {input : ShrincsGolf.Input legacy2752.sizes .sign}
    (atP : OfferAt p t)
    (high : Menu.High (initialState legacy2752 .sign input) t)
    (zero : ∀ a : Word, 0x44000 ≤ a.toNat → a.toNat < 0x48000 →
      t.getMem a = 0) :
    (t.getMem 4320).toNat = Keys.pos p ∧ Selectors t ∧
    AtLoad (height p) t (fun _ => (0,0))
```

Rewrite by atP.pos. The expression in SignLogPacketClass2752
has coefficients 1, 2^9, 2^19 and 2^28. Distributing the
multipliers 512,1024,512 in SignLogKeys2752 gives exactly
these coefficients, so omega closes after unfolding both.

For Selectors use the last part of OwnerBoot.selectors directly.
At n < 616 and i < 2 rewrite the right side backwards by
PairOrder.initialCoord input hn hi. Unfold the two selectByte
and MachineState.getByte calls. Apply high to the aligned
word. Its lower bound follows by alignToDword_toNat and
Signer.OwnerTip.w with bv_ofNat_toNat_of_lt, exactly the
calculation after keep in SignLogCapChildPairSeek2752.
The proof uses no earlier part of OwnerBoot.selectors.

For j : Fin 256 the two load addresses in readBank are the
encodings of 0x44000 + 64*j.val and that number plus 32.
The six word offsets from the first address are 0,8,16,32,40,48.
The maximum is 0x44000 + 64*255 + 48 = 0x47ff0, strictly
below the endpoint, and all sums are below 2^64. Thus all
six word reads vanish by zero. After unfolding MenuChain.load
both triples are MenuChain.zero. Each of the eight packet
words for header and serial zero reduces to zero by the shifts
and bitwise unions in MenuChain.packet. Thus payload is zero
and both components of NamedCalls.fields are zero by Fin.ext.
This proves AtLoad even without using the live-site bound.

Apply this theorem to b from ReaderNormalizedStart2752 §1
and then apply §2 at b. This identifies the row model at the
initial seek. Later queries still require a frame preserving
the appropriate lanes, selector bytes and position.
