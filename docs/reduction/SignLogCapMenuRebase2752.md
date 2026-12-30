# Reusing the owner menu after a returning sweep

## Approach

Carry a memory equality through the actual returning callbacks, alongside
ChildReady. The owner may reject a drawn offer and return with an increased
refusal counter. Comparing the next seek to the original entry on the whole
Frozen region would therefore be too strong. Keep the source of the menu
unchanged and update the reference state at exactly the refusal word.

## Estimate

The 64 owners use 64 bytes for each of four pairs of rows. Pair number
4o+2b+e starts at 0x44000 + 64(4o+2b+e). The two loads each read three
words at offsets 0, 8 and 16 relative to their respective bases, 32 bytes
apart. The last word starts at 0x47ff0. The row interval [0x44000,0x48000)
lies above the decoder scratch ending at 0x420a8 and below the control
packet starting at 0x100010. The refusal word 0x18f8 is distinct from
the header source 4320, degree word 5120, and nonce table at 0xffb400.
The companion check enumerates all row and nonce word addresses. The
proof below uses bounds independent of the sweep length.

## Math for the proof

Use the following Lean shapes, with s and t machine states and q a hash.

```lean
def MenuSame (s t : MachineState) : Prop :=
  ∀ z : Word, z ≠ 0x18f8 →
    (z.toNat < 0x1928 ∨ (0x44000 ≤ z.toNat ∧ z.toNat < 0x48000) ∨
     0x800000 ≤ z.toNat) → t.getMem z = s.getMem z

def rebase (entry t : MachineState) :=
  entry.setMem 0x18f8 (t.getMem 0x18f8)
```

For `res : resumed q l s t`, project `res.1 : Done l s t (q (query s))`.
Prove the conjunction

```lean
MenuSame s t ∧ t.getMem 0x18f8 = refusals s (q (query s))
```

by Done.frame and Done.pad. The allowed exceptions to the frame guarantee
are [0x100010,0x100070) for control and spills, [0x4000,0x4060) for the
packet, [0x42000,0x420a8) for decoding, the resume position at 0x2008
and the refusal word. These are upper bounds on writes. Away and inequality
with 0x2008 follow by interval arithmetic. The counter is the old word plus
one when drawn and not screened, otherwise the old word, with addition
in Word. This statement does not need a no-wrap hypothesis. Keep the
existing pad and slot accounting separately. In particular the equality
between the budget state and the endpoint of the final ordinary prefix
does not assert equality to the counter before the entire sweep.

Induct on Reach. The initial case is equality. Routed updates the aligned
root cursor at 0x101058, resumption has the guarantee above, and Reload
leaves memory unchanged. Compose the three equalities for every protected
address. Advanced updates the same packed step and cursor word. Thus obtain
MenuSame from the raised state to the next seek, including when no callback
runs. Supply this in the returning continuation of ReadyArrival while the
Reach witness is still available. Boundary and Fixed alone cannot imply
it, since neither constrains the row interval. Fixed also omits unaligned
addresses strictly between 0x18f8 and 0x1900, which Done.frame preserves.

Before the sweep, Inserted.keepChild protects the same addresses and
the counter itself. Its only exceptions are the aligned terminal word
in [0x104000,0x800000) by Pool.link and the chosen child frame. Hence the
cut-to-return equality composes with the sweep. For any pre-state s with
`Frozen entry s` the exact statement is

```lean
MenuSame s t ↔ Frozen (rebase entry t) t
```

At the refusal address use the definition of setMem. Elsewhere use the
pre-state equality and the unchanged memory of the reference off that
address. Consequently the original Frozen entry t holds precisely when
the counter also agrees, assuming MenuSame. No reset of the real state
takes place. The reference may be patched repeatedly, with only the
most recent counter relevant.

Rebasing must preserve the meaning of old cache certificates. Given
`MenuSame entry entry'`, prove equality of degree and header by their
single reads. For the nonce byte k < 25, e < 2, the aligned address
of 0xffb400 + 2k + e is high. For the pair of source rows use the six
offsets above. Substitute these equalities into quarterValue, halfValue
and Key.value. Key.linked for a quarter does not inspect entry. For a
half the quarter addresses and the flag premise use just the two nonce
bytes. Thus for arbitrary cache state u,

```lean
CacheOK q entry u ↔ CacheOK q entry' u
```

Apply this with entry' equal to rebase entry t. The choice bounds depend
only on the high source bank, hence also survive. TreeFrame preserves
the actual cache data through append and the sweep as in
SignLogCapChildInsert2752.md. Together these give Frozen, CacheOK and
Choices for the next descent. No extra machine steps are charged.
