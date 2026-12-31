# Separate valid openings from the loss event

At 07cc29e1e retain the entire LostBound namespace in Top2752LostBound.
Keep its imports except Top2752Open. Move the preceding two Top theorems
unchanged to Top2752FullOpening importing both modules. In particular
retain this statement under Alias29.U2752.LostBound.

```lean
theorem onMiss_lost {A : Type} (d : Keygen.Plan A) (f : Node × Node → A) (sk : SecretKey)
    (hmodel : d.tree sk = Option.map f <$> Alias29.U2752.Top.root scanFull sk)
    (g : D_lost d sk → BitVec 256)
    (hmiss : evalWithAnswerFn (extend (D_lost d sk) ∅ g) (d.tree sk) = none) :
    EmptyRoot (draws_lost d sk) g
```

Mapping f preserves and reflects none. On the first-pass success
branch the miss premise contradicts successful return. On retry,
recovery confluence identifies the miss with a root miss of the
deduplicated scan. Its pass proof and aligned draws then give the
empty-root conclusion. Neither branch needs a route for a selected
leaf. Conversely, both moved lemmas start with a successful return.
Validity supplies both trees and agreement. The route to a fixed leaf
then gives its node, bound, siblings and reconstruction. This keeps
opening proofs available even for a successful recovery.

The planned imports of ReaderInstalledFirstPaid2752 and
SignLogS11Complete2752 need only the loss side. No other planned module
imports Top2752Open. Check both roots and recheck these clients on
integration. Clients needing either picked values or openings must
now import Top2752FullOpening. Price the removal of Top2752Open at
10,409 tree bytes only if that root remains absent. Reserve the
original price of Top2752LostBound in full, including the two moved
proofs. Keep Wire2752Sig and Wire2752Split charged elsewhere.
