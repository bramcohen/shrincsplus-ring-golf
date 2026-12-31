# Transporting the launch and last writer to the grid oracle

Use the namespace and opens of Uniform2752NonceDraw at
`bramcohen/astra-w22-nonce` `0254befc1`. That file proves coupling
after restricting the hash function. The placed population needs
the opposite direction for the last writer, and its launch antecedent
uses the unrestricted oracle. Both follow at the same finite scope.

## Statements

```lean
variable {K : Type} (w : Trial K) {D : Finset Query} {H : Hash}

theorem scope_launch (agree : ∀ q ∈ D, H q = w.h q)
    (sub : rawScope w.sk w.tree ⊆ D) :
    ILaunch programs w.sk H w.p w.tree w.x w.N w.E w.Active w.Fits ↔
    ILaunch programs w.sk w.h w.p w.tree w.x w.N w.E w.Active w.Fits

theorem scope_writer (agree : ∀ q ∈ D, H q = w.h q)
    (sub : rawScope w.sk w.tree ⊆ D) (i : ℕ)
    (same : real programs w.sk H w.p w.tree i = Run w.p w.tree w.x i) :
    w.Agree i ∧
    (Diff programs w.sk H w.p w.tree w.x (Run w.p w.tree w.x i) ↔
     Diff programs w.sk w.h w.p w.tree w.x (Run w.p w.tree w.x i))

theorem launch_on_draw {Ω V : Type} {N : ℕ}
    (B : Draw Ω K V N D) (ω : {o // B.usable o}) (a s : Half)
    (onGrid : OnDraw w B ω a s)
    (launch : ILaunch programs (key a s) (B.oracle ω a s)
      (gridServiceP B.layer B.suffix ω) (B.tree ω) (B.labels ω) N
      (gridIEP B.layer B.suffix B.tree B.labels B.gate ω a s)
      w.Active w.Fits) : w.I
```

## Proof

Unfold ILaunch from ReaderSupply2752. For any witness i only the
prefix equality mentions the external oracle. Rewrite it by the first
projection of scopeWalk w agree sub i. All remaining conjuncts are
unchanged, including Fits, which closes over the original w. This
proves the equivalence without any assertion about earlier active
places computed with another hash.

For scope_writer write (e,c) for scopeWalk w agree sub i. Then
e.symm.trans same is the required trial agreement. Rewrite c by this
agreement to get rawScope of the raw component of the simulated Run
contained in D. Apply scopeStep w agree at that Run with this bound.
Its first projection identifies both follow states. Unfold Diff in
[PlayerPathReal](../../src/Uniform2752PlayerPathReal.lean) and rewrite
the left operand by this equality. The machine step on the right
uses only the service, tree and labels. This includes the sign branch
because rawScope includes the footprint of the issued sign program.
One cannot use this reasoning at an arbitrary simulated state without
a prefix or a separate scope hypothesis.

For launch_on_draw set H = B.oracle ω a s. For q ∈ D rewrite w.h by
onGrid.hash, unfold Draw.lastTable and use dif_pos ω.property. On
unfolding extend the same q ∈ D selects the in-domain branch, giving
H q definitionally. This is the agreement proof in drawCoupled.
Apply w.hIL and the forward implication of scope_launch with
onGrid.domain. Rewrite seed, service, tree, labels, size and event
using the corresponding OnDraw fields. The result is launch.

## Use with the writer

At a usable row and column take the supplied OnDraw trial there.
Use w.Keep, w.I, w.Active and w.Fits. For x1 and hX use Trial.x1
and Trial.hX wherever X is w.X. For fits convert the two exclusions
and IsSign with OnDraw and apply Trial.fits. At an agreed active sign
apply scope_writer with the same agreement used for launch_on_draw.
The first projection gives the agreement needed to build the installed
visit. [ActiveWriter](ActiveWriter2752.md) excludes the trial Diff
given that visit and its output rows. Compose with the forward
implication of the second projection to exclude the grid Diff.

No equality of functions on queries outside D is needed. These
arguments leave the existence of the installed trial, the identification
of X on the whole population including unusable rows, the installation
and the source and population estimates open.
