# Focused owner order audit

Conditional pass on FocusedOrders2752 at astra-w23-census
db9123ef9 against Orders at 230eb322a and the focused decision
in ReaderNormalizedStart2752. This checks the read and callback
adapters. The physical traversal and resumption premise of
return_of_order remains separate.

## The correct domain of the read identity

At the identity Basis.rho, Basis.atom_read reads the unfocused
answer on each atom. The proposed counterexample is valid for
every place p. At .ring 1 0 7 0 1 0 the high-degree row-one
packet fails the public residue test and the low ring test.
It differs from every zero-load quarter at the same site by
its first operand and from other sites by injectivity. Thus a
constant-one replacement changes this answer to zero under
focus. It is outside the required image.

Here is a smaller invariant for the restricted read proof. Use
the opens and namespace of SignLogOwnerNumber2752 and the
following signature.

```lean
def ZeroQuarter (a : Atom) : Prop :=
  ∀ i n x y, a = .ring 1 i 7 n x y → x = 0 ∧ y = 0

theorem image_quarter {w : ℕ} (hw : w = 16 ∨ w = 32 ∨ w = 64)
    (j : Ports w) :
    let a := number hw (fun _ => (0,0)) j
    ZeroQuarter a ∧ a.start < 4*w
```

Prove preservation of ZeroQuarter under Named.glue by cases
on the sum. For Named.addSite take the same fact on the new
embedding and split on the sum again. Each of the seven
Named.finish additions has degree 6-j with j < 7, so the
equality to degree seven is impossible. quarterAt starts at
the literal zero pair. halfAt adds only row zero and tipAt
and subtreeAt add only constructors disjoint from ring.
Induct on k in subtreeAt, eliminating the transports by the
equalities of block_left and block_right. Thus the glued
embedding at numberAt preserves the invariant as well.
For the bound use the **existing** Named.span of the final
glue before projecting run. Its base is siteBlock k 0 = 0
and its length is twice 2^(k+2). For k = 3,4,5 this is 64,
128,256 respectively. Reduce number in its three branches.
On a row-one quarter the start field is exactly the site.

With this lemma each model input lies in E. For a quarter use
the zero pair, the genuine site bound and the five-way nonce.
Every other ring input is row zero or has degree below seven.
For tip and merge use the residues and exact row as in
FocusedOrders. For the header use the offer residue and exact
row, independently of the port enumeration. Hence the two
read equations follow from atom_read and draw_response.
No change of the probability law of unused coordinates is
needed.

## Callback check

In return_of_order use the cons case of Ordered.run up to
winning, replacing acquisition of the callback by
Ready.execute. The size needed by winning follows from
slots u = slots s. The same equality of pad transports both
the bound and Wins, which depends on the state only through
14-pad. In the success case Done.selected_iff.mp gives the
status and no veto. Pattern matching on Done.exit leaves only
select and its third field Back. In the continuing case the
actual Done and Resume yield I t ys. The induction arguments
are then the returned pad bound, slot bound and Wins on ys.
Prefix.trans twice gives the desired prefix. There is no fuel
premise in the isolated existential and no Typed premise.

The initial equalities follow from FreshCounters by unfolding
OwnerPass.pad and OwnerPass.slots at count = 1150000. The
list length bound follows from take even when the raw draw
list has fewer elements. Good gives Nodup on the order and
only the priced prefix length. Absence of overflow is a
separate premise in the good branch of model_short. Together
these explain the shape of the adapter. Neither fact by itself
proves the prefix to the next physical offer or the Ready
fields there. In particular count nonzero alone gives neither
the links nor the count table required by Ready.
