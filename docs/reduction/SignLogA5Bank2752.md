# A missing premise at the HT2 reveal

The HT2 report supplies the digit, but the value it selects is from HT3.
Take the first mark of leaf zero. Set the 21 doublewords at 0xe40000+8*i
for i from 0 through 20 to 0x0000000200000002. Regardless of the first
digit the selected high word is 2. The packed integer is at least 2^129,
strictly above 131 times 2^121. For any other selected leaf shift the
42 four-byte slots by 945 times its index, allowing for odd alignment.

The source and result words are different. Reveal.Written puts that
third word at 0x70a90. Thus even an alternative Stage with the same
following state cannot supply a bounded source. This refutes an inference
from the report's selected digit and pointer bounds alone. It does not
assert existence of a full passing Paid tuple. Showing a counterexample
to the entire lowerBodyGoal would additionally require such a tuple.

Returned.trace ends at tree. ScanAt constrains the saved path records,
count tables, log, bitmap, header, pads, seed and high memory beginning
at 0xff6000. None identifies these split-bank records with tree. Paying
does preserve them from old, which leaves the initial gap at old.
Furthermore LowerCall.Preserved has a gap from 0x80000 to 0xff6000.
A producer needs a bank invariant on old and must propagate it through
decode, HT3 walk and the lower call. Each failure returning to the scan
must preserve the invariant as well. For the next two stages it is the
preceding lower builder whose selected mark buffer has to survive.

Use the following local tests and sufficient condition.

```lean
def TopBank (s : MachineState) : Prop :=
  ∀ k, k < 389340 → (OwnerCodec.bytes (Retained.read s k)).toNat < 2^121 * 131

theorem TopBank.move (b : TopBank s) (kept : Retained.Kept s t) : TopBank t

theorem TopBank.marks (b : TopBank s) (leaf : (s.getMem 0x1100).toNat < 412)
    (j : ℕ) (hj : j < Attached.count .ht2) :
    (OwnerCodec.bytes (Attached.markValue .ht2 s j)).toNat < 2^121 * 131

theorem badFirst (bad : ∀ k : ℕ, k < 42 →
    s.getWord32 (Reveal.Top.high (945 * (s.getMem 0x1100).toNat + k)) = 2) :
    ¬ (OwnerCodec.bytes (Attached.markValue .ht2 s 0)).toNat < 2^121 * 131

theorem badHandoff (bad : z.getMem 0x70a90 = 2) : ¬ handedStep x d .ht2 s y u z
```

TopBank.move is pointwise substitution. For marks use read_eq and
mark_bounds. For badFirst specialize at 41 minus the first digit in
natural subtraction. For badHandoff use Handed.after.marks at zero
and the same numerical contradiction. These checks do not assume a
hash answer distribution or an execution time bound.
