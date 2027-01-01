# Separate the top leaf values from the machine loop

In Alias29SrLeafValues import Alias29TreeField and Alias29TreeLeafRun.
Keep the opens of Alias29SrValues except for FieldTree.Sr.

```lean
namespace Alias29.Images.Tree
open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2795.Scheme FieldTree
noncomputable section
def coefficients (sk : SecretKey) (h : Hash) (i : Nat) :=
  evalWithAnswerFn h (coefsM (seed128 sk) 3 0 (i/12))
def topLeaf (sk : SecretKey) (h : Hash) (i : Nat) :=
  (evalWithAnswerFn h (htLeafM 3 0 i (coefficients sk h i) [])).1
def topLeaves (sk : SecretKey) (h : Hash) := (List.range 412).map (topLeaf sk h)
end
end Alias29.Images.Tree
```

Keep FixedLeaf.all of Alias29SrStable with its exact statement

```lean
theorem all (sk : SecretKey) : topLeaves sk h = topLeaves sk g
```

Here the included variable is e : Agree h g. For each index in the
range, co e gives the same coefficients, with the same secret seed
and the same quotient by twelve. Rewrite to one coefficient list.
Apply leaf e with that list and empty digits. Taking the first
projection gives the equality of topLeaf. List.map_congr_left
then gives the statement. This argument covers the final incomplete
group without assuming a multiple of twelve. Neither the execution
loop nor its evaluation theorem occurs in this reasoning.

Have SrValues import the new definitions and keep its entire proof
sequence. In SrStable import the new definitions in place of SrValues.
Keep SrValues explicitly in SrClean and ColumnSaltTree for callers
using the old execution API. SrMessage and ColumnFamilyHt can instead
continue to use just the stable interface. No change of price or time.

Run `python3 -I -B docs/reduction/scripts/LeafValues2752.py DIR REPORT`
on the JointDefinitions inputs. Four lines have SHA256
`b1d7193db70a95fe2060ad272d725fb0332791b664b5f990f27ff51f98c3a436`.
With the same 200 roots this removes 28 modules at 128851 machine
and 42192 support bytes before the replacement cost. Restore charges
if another root uses the loop or depends on its proof.
