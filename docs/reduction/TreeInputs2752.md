# Shared tree code, search addresses and leaf computations

Combine [FoldImports](FoldImports2752.md) at 6a2082ae9 and
[LeafValues](LeafValues2752.md) at 952daf053. Keep every declaration
under its old name. Introduce two modules.

## Code inputs

With the opens of Alias29TreeChain, import Alias29TreeHash in
Alias29TreeInputs and move the following declarations there.

```lean
namespace Alias29.Images.FieldTree
def CODE_run_chain := unpack 32 45 Sections.CODE_run_chain
namespace Sr
abbrev ad (b : Word) (i : Nat) : Word := b + BitVec.ofNat 64 (4 * i)
end Sr
end Alias29.Images.FieldTree
```

TreeChain uses this code in its private slices and execution proof.
TreeFold and TreeLeafBase only require the code list for their layout
propositions. Import TreeInputs in TreeChain and TreeFold. Add
TreeChain in TreeFoldRun for the use of runChain_spec. SrSort already
imports TreeChain, so remove its local definition of ad. The value of
every address in SrAt remains definitionally the base plus four
times the instruction index, reduced in Word. Use TreeInputs in
SrSpec. The twins test there checks Nodup on projected values.
Neither the sort routine nor its decidability instances for tw and
Dup are used to decide that test. Keep SrTwins available explicitly
in SrHash, SrModel and SrLeaves for the execution side.

## Leaf computation

In Alias29TreeLeafModel import Alias29TreeDouble. With the opens of
Alias29TreeLeafRun in Alias29.Images.FieldTree move precisely

```lean
def htLeafM (l tree lf : Nat) (coefs ds : List Nat) : OracleComp HashSpec (Node × List Node) := do
  let cs ← seqM (fun c => do
    let mid ← htChainM l tree lf c 0 (htW l - 1 - ds.getD c 0) (startOf coefs lf c)
    let fin ← htChainM l tree lf c (htW l - 1 - ds.getD c 0) (ds.getD c 0) mid
    pure (fin, mid)) (foldA l) 0
  let ts ← seqM (fun c => do
    let mid ← foldChainM l tree lf c (cs.map Prod.fst) 0 (htW l - 1 - ds.getD c 0) (startOf coefs lf c)
    let fin ← foldChainM l tree lf c (cs.map Prod.fst) (htW l - 1 - ds.getD c 0) (ds.getD c 0) mid
    pure (fin, mid)) 3 (foldA l)
  let ans ← hQuery (wireFoldLeaf l tree lf (ts.map Prod.fst))
  let nd ← leafFinM l tree lf ans
  pure (nd, (cs ++ ts).map Prod.snd)
```

There is no equality requiring an oracle hypothesis. The first seqM
uses exactly the same range, starts and two lengths as before. Its
ordered list of first projections becomes the parameter of both
foldChainM calls in each of the next three steps. The wire still uses
their first projections, and the returned list concatenates second
projections in the original order. In particular an empty digit
list still uses the zero default everywhere. The terms are identical
by unfolding. The computation uses startOf from TreeLeafSim and
wireFoldLeaf and leafFinM from TreeDouble. It uses no saved-slot
address, instruction simulation or proof of the leaf layout.

TreeLeafRun keeps TreeLeafTail and imports TreeLeafModel, retaining
its original layout theorem. In SrLeafValues and JointDefinitions
switch from TreeLeafRun to TreeLeafModel. In particular the proof of
FixedLeaf.leaf may still unfold htLeafM. Existing clients using the
machine theorem through TreeLeafCodes still have TreeLeafRun.

## Price and checks

Run `python3 -I -B docs/reduction/scripts/TreeInputs2752.py DIR REPORT`
with the ResidualImports inputs. The 17 lines have SHA256
`043d2618fb535c0ec7f08ab9af3fd79fe2496003c565442e4be0e9ad9a3b0227`.
Represent each new file by its only dependency. The four leaf edges
represent the three joint clients and one stability client.
The previous closure loses ten modules, 84,910 program and 53,537
support bytes. Charge the two new files and surviving import changes
before taking any credit. Check the original execution roots too.
The projection assumes they are outside the final closure. If a
layout proof is independently required, reprice its entire path.
