# Delay the fold execution proof until the layout proof

On 55ad2c65f change only three import lists. In Alias29JointDefinitions
replace Alias29TreeKeyLeaf by Alias29TreeField and Alias29TreeLeafRun.
In Alias29TreeLeafBase replace Alias29TreeFoldRun by Alias29TreeFoldPost.
Add Alias29TreeFoldRun to Alias29TreeLeafCodes.

The first change keeps the field and the leaf operations for the wire
and judge definitions. The removed key leaf module adds fromNode,
fullNode and the key execution lemmas. No declaration in the word
definitions uses those. The second change keeps every dependency of
the fold execution proof. Its two public results runFoldHigh_of and
runFoldLow_of have their users in LeafCodes. The third change gives
them back there. The transitive imports of LeafCodes are therefore
unchanged. JointWord still gets the full key API via PreTools.

In the [interior graph](SignerInterior2752.md), JointDefinitions is
represented by its imports in three clients. Redirect all three at
once and charge the actual shared import change once. Paths through
TreeKeyLeaf now enter TreeField or TreeLeafRun directly. No remaining
path reaches LeafCodes, and postponing the two fold results removes
the last edge to FoldRun. Check by recomputing reachability with

`python3 -I -B docs/reduction/scripts/FoldImports2752.py DIR REPORT`

using the same frozen inputs. The four output lines have SHA256
`ce3897dc46a1760ad45ef4210cd3ba06d396a605a4300fb0b00ce6ee992e9f36`.

Remove 17,955 and 3,150 support bytes and 3,205 program bytes.
Charge 24 program bytes and one support byte for imports.
The 24,285 B saving assumes the three joint clients and leaf clients
still elaborate, with no independent demand for the old execution API.
Check LeafCodes too even though its extra import is outside this route.
No theorem statements or proof terms change.
