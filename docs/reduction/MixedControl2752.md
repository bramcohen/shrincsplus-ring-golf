# Comparing physical snapshots through model suffixes

Use ReaderPhysicalReturn2752 on `bramcohen/astra-w19-supplier`
`2198dedaa`, in the Count namespace with the opens at
Vectors.controlOfTraces. Also open typedUnique from the same A5
namespace as typedOnCommon.

The hashes of the two model suffixes need not be either physical
hash. This matters when a successful reference certifies projected
labels only at present ranks. Vectors.controlOfTraces instead binds
the prefix oracle to the corresponding reading.

## Statements

```lean
theorem Vectors.controlMixed {p : P} {a b : Reading p}
    {i j start : MachineState} {n m : ℕ} {H G : Hash} {xs ys : List Query}
    (left : a.2.2.Realized a.1 a.2.1) (right : b.2.2.Realized b.1 b.2.1)
    (l : a.2.2.Returns i) (r : b.2.2.Returns j)
    (ti : Typed i) (tj : Typed j)
    (u : Prefix image H ownerStop start i n)
    (v : Prefix image G ownerStop start j m)
    (tu : TracePrefix H ownerStop start i n xs)
    (tv : TracePrefix G ownerStop start j m ys)
    (agree : ∀ q ∈ xs, q ∈ ys → H q = G q) :
    n = m ∧ Vectors.SameControl a b

theorem Vectors.controlInstalled {p : P} {a b : Reading p}
    {i j start : MachineState} {n m : ℕ} {H : Hash}
    (left : a.2.2.Realized a.1 a.2.1) (right : b.2.2.Realized b.1 b.2.1)
    (l : a.2.2.Returns i) (r : b.2.2.Returns j)
    (ti : Typed i) (tj : Typed j)
    (u : Prefix image H ownerStop start i n)
    (v : Prefix image H ownerStop start j m) :
    n = m ∧ Vectors.SameControl a b
```

For controlMixed apply typedOnCommon u v tu tv ti tj agree. For
controlInstalled apply typedUnique u v ti tj directly. In each case
retain the second equality n = m, substitute j by i using the first
equality, and apply Vectors.controlOfReturn left right l r. Explicitly,
Returns.same composes each hot-slot equivalence through i, transports
the hot premise before comparing the half links and compares the two
roots for each owner through that same i. controlOfFlags then compares
the present and pick predicates. None of these operations transports
a Realized proof to a new hash.

## Application to the installed route

Use the two one-sided constructions in ReaderPhysicalPreview2752
§“Compare two eligible successes by one model start” at the revision
above. Choose start once as the first model seek of the first payment,
including its startup bank. Use H equal to the installed answer
function for both model suffixes. There is no prefix from startup to
start required under H. Supply each reference's Realized proof on its
own data. At each mixed callback use that reference's flags, live
links and owner roots to give Returns at its own right endpoint. These
are the two distinct l and r premises before applying controlInstalled.

For each cold tip, first preview on the reference hash on both sides.
Keep its entire live set through the successful endpoint as in §2.4.3.3.5
of the census. This covers a tip even when its candidate is discarded.
At a demanded coordinate the reference support equation then compares
its projected label to the installed vector. Repeat independently for
the other reference. The demands need not be aligned between physical
histories. Warm reads use the preserved book in that reference's
replay. Only the two model suffixes are compared by uniqueness.

A support comparison by itself does not give the agree argument of
controlMixed. As a simple example a projection to the low bit sends
0 and 2 to the same value, with different words. The installed
specialization avoids that obligation by using one actual function
on both model suffixes. Common carry, eligibility, public demands,
the mixed transitions and Returns at the two callbacks are still
required in §§2.1.6.8 and 2.4.3. The equality of lengths concerns
the model suffixes alone.
