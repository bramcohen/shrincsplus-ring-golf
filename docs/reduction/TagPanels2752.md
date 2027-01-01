# Installing a quiet panel at a live tag

Use the namespace and opens of
[ReaderPanels](../../src/Uniform2752ReaderPanels.lean), also importing
[ReaderLogAssembly](../../src/Uniform2752ReaderLogAssembly.lean) and
opening _root_.Alias29.U2752. The program in the slot matters.
[SignLogImage](../../src/SignLogImage2752.lean) proves sizes_same by
reflexivity. This permits using a ReaderLeaf for the logged service.
It does not identify the two images or their actions.

## One function before observation

```lean
theorem beforeTag {W B A : Type} (tag : W → Option B) (read : W → A)
    (fallback : B → A) :
    (∃ f : B → A, ∀ w b, tag w = some b → f b = read w) ↔
    ∀ u v b, tag u = some b → tag v = some b → read u = read v
```

For necessity compose the two equations through f b. For sufficiency
work classically. At b with a witness to ∃ w, tag w = some b use
read of the chosen witness. Otherwise use fallback b. For a required
equation the actual w proves existence. Reduce the dependent
conditional and compare the chosen witness to w by the given
implication. No function out of an empty fibre was chosen. Proof
irrelevance identifies the existence proofs used in the conditional.

Use A = ReaderLeaf for the full leaf, or a tuple of just the
pre-observation fields used to construct it. One joint choice avoids
mixing a desk from one observation and coins from another. If only
a projection is invariant, instantiate the theorem on that projection
and require the remaining fields directly from b. A weaker equality
of tag probabilities cannot supply this condition. For example, set
W = Bool, B = Unit, tag constantly some () and read the input bit.
Both observations have the same tag but no f can recover the bit.
This is a test of the proposed interface, not a claim about the
project's actual selector. The fallback must also meet any separate
requirements imposed on unused tags.

## Logged slot

```lean
theorem logPanelService {K Z : Type} [DecidableEq K] [Fintype Z]
    (T : Tags K Z) (leaf : T.B → ReaderLeaf)
    (a : ShrincsGolf.Adversary SignerLog.sub.sizes) (Q : ℕ) (b₀ b : T.B) :
    ∃ s, (Log.slots T a Q (fun j => (leaf j).physical) b₀ (some b)).service =
      some s ∧ s.Four ∧ s.Calm
```

Set p = (leaf b).physical and pg = machinePrograms SignerLog.sub.
Unfold Log.slots at some b, so the fallback index b₀ disappears.
The desired s is p.tag pg a (Q−2) by definition. Obtain a witness
s' with service = some s' and s'.Four from p.paid pg a (Q−2).
Reduce the service to some s and use Option.some.inj to substitute
s' = s. Apply p.calm pg a with q inferred as Q−2. This proof uses
[ReaderCalm](../../src/Uniform2752ReaderCalm.lean) directly on the
logged program. Applying panels_service to the original program
would give the wrong compiled tree.

In ReaderLeaf.physical the scan is quietScan of the carry, and
quiet holds by reflexivity. The panel is desk.panel with false
grants, the coordinate function Desk.labels eliminates Empty, and
the classifier is the constant function with value seedBid desk.quote.
Coins and pk are the two corresponding leaf projections. For none,
Log.slots uses just the fallback's scan, quiet proof and no service.
Consequently this construction works uniformly in b₀ for the
some branch but gives no numerical estimate of a none observation.

The outstanding input is one actual carry, desk, private tape and
public key per tag, compatible with the pre-observation law. In
particular the desk must produce the required partial replies and
bids on the unpacked history. This is a construction for the
empty-coordinate reader. It gives no representation theorem for an
arbitrary nonempty-coordinate service.
