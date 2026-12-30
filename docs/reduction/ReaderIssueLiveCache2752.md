# R3 owner cache across the two quarter calls

Use ReaderIssueMenu2752 at 4881336586. Its preserve lemma handles a
single chain. Extends alone cannot carry a pending link. For example,
start with all flags zero and change just the low link of a cold half.
Both caches are valid and each extends the other. The first link can
therefore disappear between two Ensured results. MenuMiss.FrameAt also
leaves the current side writable.

Work in Alias29.U2752.Signer.ReaderMenu. Fix F : Ref, o : Fin 64,
i : Fin 2, b : Fin 25, H = Key.half o i b and C j = child F o i b j.
The cut is immediately before writing the first child pointer. Take
a quarter transition QStep F H k j s t to consist of

* a state a after the pointer store and probe, with every read except
  H unchanged, the H flag unchanged and its link equal to
  replaceWord32 (read s H).link j.val ((ptr k).truncate 32),
* either a nonzero k flag at a and t = a (up to equal cache reads),
  or a Launch F k a u with both loads at u equal to inputs F k,
  and Done u t F.hdr (ptr k) (MenuChain.spec F.q u F.hdr
  (base k) (degree F k) (tag k)).

This uses the actual chain spec, without assuming the reference result.
At the half call use a Ready state a with the same cache reads as v
and registers x6 and x7 pointing to C 0 and C 1 respectively.

```lean
theorem coldHalf {F : Ref} {o i b} {s t v a : MachineState}
    (valid : ValidCache F s) (cold : (read s (.half o i b)).flag = 0)
    (first : QStep F (.half o i b) (child F o i b 0) 0 s t)
    (second : QStep F (.half o i b) (child F o i b 1) 1 t v)
    (same : ∀ k, read a k = read v k)
    (ready : MenuChain.Ready a F.hdr (base (.half o i b))
      (degree F (.half o i b)) 0 (ptr (.half o i b)))
    (left : a.getReg .x6 = ptr (child F o i b 0))
    (right : a.getReg .x7 = ptr (child F o i b 1)) :
    ∃ z, MenuChain.Path F.q a 243 8 259 z ∧
      Ensured F (.half o i b) s z ∧
      ∀ k, k ≠ .half o i b → k ≠ child F o i b 0 →
        k ≠ child F o i b 1 → read z k = read s k
```

The pointer store is Quiet because H is cold. On a hit transport warm
across equal reads. On a miss rewrite spec by the two input equalities,
apply preserve and use other followed by Launch.frame at every key
except the quarter. In particular H is distinct by constructor, so its
flag stays zero and its new link survives. Apply this argument twice.
The second replacement keeps word zero and sets word one. Thus both
links are correct, including when both quarters hit. Move the first
exact quarter across the second by Extends. The two roots are now the
ordered inputs and their flags discharge deps. Run the half chain,
retain Done for its frame, and compose the three extensions. Outside
the three keys compose the pointwise equalities even for cold slots.

This is a preservation theorem at instruction cuts. It does not infer
those cuts from the weaker existential MenuMiss.Filled, prove fetch
transport, or assume the half was already linked on entry.
