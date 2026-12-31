# Shared header and simulation facts before the leaf loop

On 3f658e1ac, after [TreeInputs](TreeInputs2752.md), move six
declarations to the end of Alias29TreeFold inside the same namespace
Alias29.Images.FieldTree. Keep their proofs.

```lean
abbrev L_MAX : Nat := 22
abbrev KIND_WOTS_LEAF : Nat := 1
def startOf (coefs : List Nat) (lf ch : Nat) : Node := BitVec.ofNat 129 (polyAt (L_MAX * (lf % 12) + ch + 1) coefs)

theorem fold_bits (a b c : Nat) (ha : a < 2) (hb : b < 2) (hc : c < 2) :
    (BitVec.ofNat 64 ((b + 2 * c) * 2 ^ 41) ||| (BitVec.ofNat 64 a <<< 40) : Word) = BitVec.ofNat 64 (a + 2 * b + 4 * c) <<< 40

theorem fold_hdr (K l lf c st : Nat) (x y z : Node) :
    ((BitVec.ofNat 64 ((nodeHiBit y + 2 * nodeHiBit z) * 2 ^ 41) ||| (BitVec.ofNat 64 (nodeHiBit x) <<< 40)) ||| packHdr0 0 K l lf c st 0 : Word) = packHdr0 0 K l lf c st (hiMaskOf [x, y, z])

theorem SimRun.bind_flat {image : Image} {s : MachineState} {α β : Type}
    {ideal₁ : OracleComp HashSpec α} {ideal₂ : α → OracleComp HashSpec β}
    {m₁ m₂ : Nat} {P₁ : MachineState → α → ExecCost → Prop}
    {Q : MachineState → β → ExecCost → Prop}
    (h₁ : SimRun image s ideal₁ m₁ P₁)
    (h₂ : ∀ t a c₁, P₁ t a c₁ → c₁.steps ≤ m₁ →
      SimRun image t (ideal₂ a) m₂ (fun u b c₂ => Q u b (c₁.add c₂))) :
    SimRun image s (ideal₁ >>= ideal₂) (m₁ + m₂) Q
```

Each of a, b and c is zero or one. The bit at position 40
contains a, and positions 41 and 42 contain b and c respectively.
There is no overlap or truncation in 64 bits. The eight cases prove
fold_bits. For fold_hdr, expand hiMaskOf on the three nodes in order.
It is the weighted sum of their high bits with weights 1, 2 and 4.
Apply fold_bits and commute the fixed part past the bitwise union.
The sum is at most seven, hence below 2^24 as required by
packHdr0_or_hiMask. The wire header in the scan can use this
equality without the execution of any pair loop.

For bind_flat use SimRun.bind, keeping the intermediate state, result
and cost existential. Its conclusion records Q at the two costs
added in order and the equality with the final cost. Eliminate the
witnesses, substitute that equality and retain Q by SimRun.conseq.
No bound on individual instructions is strengthened. The flat bind
is required by HT3KeygenSimChain and HT3KeygenSimLoop even though
they do not use the leaf layout.

TreeDouble now imports TreeFold directly. Top2752Leaves already
imports it, so drop its LeafSim import. Restore LeafSim explicitly
in TreeDoubleRun and SrHash for execution clients. Leave FoldPost
and the leaf modules intact except for moving the declarations.
Code still using them gets the same names through TreeFold.

Run `python3 -I -B docs/reduction/scripts/FoldHeader2752.py DIR REPORT`
with the TreeInputs inputs. The eight lines have SHA256
`cfbe4caee1c29c09e820674e99d1bc3a89916166710035b320659cce905d89cc`.
The frozen graph removes four support modules totaling 37,445 B.
Charge the signed changes to TreeFold, TreeDouble and Top2752Leaves.
Check the combined roots, particularly the keygen simulation clients.
