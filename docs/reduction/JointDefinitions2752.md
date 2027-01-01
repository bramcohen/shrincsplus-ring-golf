# Share the word definitions separately from machine proofs

The carry constant needs only Nat arithmetic. In Alias29JointCarry
retain exactly

```lean
namespace Alias29.Images.FieldTree.Pre
def htCarryT (l : Nat) := if l%2 = 0 then 54398 else 55563
end Alias29.Images.FieldTree.Pre
```

Import this leaf from Alias29PreBlocks. Move the full declaration
sequence from Alias29JointWord to Alias29JointDefinitions unchanged,
with imports Alias29TreeKeyLeaf, Alias29SrSpec and Alias29JointCarry.
Leave Alias29JointWord importing the two original modules and this
new one for existing clients.

The equality argument is definitional. The wire query and 144-bit
threshold retain their types in Alias29.Images.FieldTree.Sr, including

```lean
abbrev TAG_H_WOTS : Nat := 4
abbrev K_HIT_144 : Nat := 128070
-- With the opens of Alias29JointWord
def wireHWots (layer tree leaf ctrL : Nat) (left right : Node) : Query :=
  mkQuery 1 (by decide) fun w =>
    if w = 0 then BitVec.ofNat 64 (
      TAG_H_WOTS +
      (layer % 16) * 2 ^ 8 +
      (leaf % 4096) * 2 ^ 12 +
      (ctrL % 2 ^ 24) * 2 ^ 24 +
      nodeHiBit left * 2 ^ 48 +
      nodeHiBit right * 2 ^ 49)
    else if w = 1 then BitVec.ofNat 64 tree
    else if w = 2 then nodeLo0 left
    else if w = 3 then nodeLo1 left
    else if w = 4 then nodeLo0 right
    else if w = 5 then nodeLo1 right
    else 0
```

Specifically the query still has one block. Its first word uses the
same tag, layer, leaf, counter and high node bits in their original
positions. Word one gives the tree, words two through five give the
two low halves of each node, and the remaining words are zero.
Thus the proofs projecting the words of this query in VerifierLayerWire
and Alias29ColumnFamilyTopWire continue to unfold the same definition.
In Uniform2752FinalPExtMeterRates, rateOffer2752 still reduces to
`(128070 : ℚ) / 2^144`. The parity branch in the decoder uses precisely
the moved htCarryT. Keep the whole decoder and the Judge construction
so later consumers can also use the original unfolding equations.
None of these arguments requires running the lazy tree or proving
the prelude code correct. Replace the old import for those three
clients only. No μG or time credit.

Run `python3 -I -B docs/reduction/scripts/JointDefinitions2752.py DIR REPORT`
on the LivePick inputs. Six lines have SHA256
`3bb9d4774445b33b142c521f3d00153a5125b87cf57ffc783f56d63ed7e81df8`.
For 200 fixed roots, changing the first two clients leaves the old
branch reachable. Changing all three disconnects 13 modules, 159036
machine and 19442 support bytes. Charge the new files and client
edits, and restore any still required dependencies before integration.
