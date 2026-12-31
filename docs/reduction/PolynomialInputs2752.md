# Polynomial values and node projections without the routine

At b09e0797a retain the arithmetic prefix of Alias29TreeMul
through mm_math. The execution suffix beginning at the four blocks
moves verbatim to Alias29TreeMulRun importing TreeMul. In particular
the same intermediate register values and final machine theorem are
available on importing the suffix. The names P_F, NatRegs, sltu_toNat,
or57, or57' and mm_math still come directly from TreeMul.

Use a new Alias29TreePolyInputs with the original imports, namespace
and opens of TreePoly. Move these statements with their proofs.

```lean
theorem bv_and_not_one_of_even {a : Word} (h : a.toNat % 2 = 0) : a &&& ~~~1#64 = a
def StackOK (s : MachineState) (n : Nat) : Prop :=
  (s.getReg .x2).toNat % 8 = 0 ∧ 0x200000 + n ≤ (s.getReg .x2).toNat ∧ (s.getReg .x2).toNat ≤ MEMORY_BYTES
/-- The `n` bytes below the stack pointer. -/
def stk (s : MachineState) (n : Nat) : Nat × Nat := ((s.getReg .x2).toNat - n, (s.getReg .x2).toNat)
def NodeRegs (s : MachineState) (a b c : Reg) (nd : Node) : Prop :=
  s.getReg a = nodeLo0 nd ∧ s.getReg b = nodeLo1 nd ∧ s.getReg c = BitVec.ofNat 64 (nodeHiBit nd)
def NodeAt (s : MachineState) (addr : Word) (nd : Node) : Prop :=
  s.getMem addr = nodeLo0 nd ∧
  s.getMem (addr + 8#64) = nodeLo1 nd ∧
  s.getMem (addr + 16#64) = BitVec.ofNat 64 (nodeHiBit nd)
def polyAt (x : Nat) : List Nat → Nat
  | [] => 0
  | c :: cs => (c + x * polyAt x cs) % P_F

theorem polyAt_lt (x : Nat) (cs : List Nat) : polyAt x cs < P_F
theorem node_nat {x : Nat} (hx : x < P_F) : nodeLo0 (BitVec.ofNat 129 x) = BitVec.ofNat 64 x ∧ nodeLo1 (BitVec.ofNat 129 x) = BitVec.ofNat 64 (x / 2 ^ 64) ∧
    nodeHiBit (BitVec.ofNat 129 x) = x / 2 ^ 128
theorem nodeRegs_nat {s : MachineState} {a b c : Reg} {x : Nat} (hx : x < P_F) (h : NatRegs s a b c x) : NodeRegs s a b c (BitVec.ofNat 129 x)
```

For the parity fact compare each bit. At position zero the input
bit is zero by evenness. At other positions the mask bit is one.
For evaluation the empty list gives zero, strictly below P_F.
Every nonempty evaluation is a remainder modulo that positive number.

For x below P_F we have x below 2^129. Conversion to the node is
exact. The low and middle words select the low 64 bits of x and
of x divided by 2^64. For the last bit the quotient by 2^128 is
already below two, so taking its parity gives the quotient itself.
Substituting these three equalities in NodeRegs gives NatRegs.
Keep nodeAt_nat with the execution proofs. The two node lemmas
use the same node_nat.

Have TreePoly import both TreePolyInputs and TreeMulRun. Restore
TreePoly explicitly at TreeDiv so the execution side still receives
the lane tactics. TreeDigits and SignHalfUpper2752 import just
TreePolyInputs in place of TreePoly. Keep the image import of the
chosen SignHalfUpper2752 version. In particular, integration using
LegacyImages2752 keeps that redirect. Two further signer clients
of TreeMul on the frozen inventory use its arithmetic prefix.
Recheck those clients on the integrated signer branch.

Run `python3 -I -B docs/reduction/scripts/PolynomialInputs2752.py DIR REPORT`
with the TreeGroups inputs. The first eleven lines represent two
physical imports, ten through TreeDigits and one direct. The 15
lines have SHA256
`249f635546d04b2561778987372f3b4812154cbd836c0d23c138fc5fa2e09b84`.
Against 27,629 planned support bytes charge TreeMul and TreePolyInputs
in full plus the two signed import changes. No saving is realized
until the execution suffixes are absent from the linked path.
