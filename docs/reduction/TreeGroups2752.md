# The common coefficient computation before execution

Continue [TreeTerms](TreeTerms2752.md) at 0f8c9c2ba. In the
Alias29.Images.FieldTree namespace import Alias29TreePoly for the
new Alias29TreeDigits. Use the opens of TreeDiv. Move

```lean
theorem accessValid_of_align8 {a : Nat} (h8 : a % 8 = 0) (hhi : a + 8 ≤ MEMORY_BYTES) :
    accessValid (BitVec.ofNat 64 a) 8 = true
def coefsOf : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, X => X % P_F :: coefsOf n (X / P_F)
```

Because a+8 is in memory, a fits in a word. Reducing the two
word projections in accessValid_of_nat leaves the supplied end
bound and alignment. Keep FIELD_coefs and the register proofs
in TreeDiv. The recursive coefficient definition is unchanged,
including its low digit first and all leading zero padding.

In Alias29TreeGroups import TreeDigits and keep Alias29PkCalls
from TreePrf. The latter is already reachable on another path.
Use the opens of TreePrf and
the htN open from TreeCoef. Move the following declarations.

```lean
def joinAns : List (BitVec 256) → Nat
  | [] => 0
  | a :: as => a.toNat + 2 ^ 256 * joinAns as
theorem writeHash_pc (s : MachineState) (ans : BitVec 256) :
    (writeHash s ans).pc = s.pc + 4#64
theorem writeHash_getReg (s : MachineState) (ans : BitVec 256) (r : Reg) :
    (writeHash s ans).getReg r = s.getReg r
theorem joinAns_lt : ∀ as : List (BitVec 256), joinAns as < 2 ^ (64 * (4 * as.length))
theorem joinAns_limb : ∀ (as : List (BitVec 256)) (j i : Nat), j < as.length → i < 4 →
    BitVec.ofNat 64 (joinAns as / 2 ^ (64 * (4 * j + i))) = (as.getD j 0).extractLsb' (64 * i) 64
def grpLeaves (l g : Nat) : Nat := min 12 (htN l - 12 * g)
def grpCalls (l g : Nat) : Nat := grpLeaves l g + 1
def grpCoefs (l g : Nat) : Nat := 2 * grpLeaves l g + 1
def nGrps (l : Nat) : Nat := (htN l + 11) / 12
def coefsM (seed : BitVec 128) (l tree g : Nat) : OracleComp HashSpec (List Nat) := do
  let as ← seqM (fun c => hQuery (wirePrfHt l tree g c seed)) (grpCalls l g) 0
  pure (coefsOf (grpCoefs l g) (joinAns as))
```

Preserve both simp attributes. The program counter equality is
definitional and the register equality follows by cases on the
register. For the length bound use induction on the answer list.
The empty value is zero. For a cons let B be the tail bound.
The tail is at most B−1 and the low answer at most 2^256−1,
so the sum is less than 2^256 B. For the limb equation, j below
length excludes the empty list. At j = 0 each of the four shifts
selects a 64-bit subword entirely in the first answer. For j+1
the divisor is 2^256 times the previous divisor. Divide by 2^256
first. The low answer vanishes and the remaining quotient is the
tail value. Apply induction with j and the same i. Keep the
existing proofs. The two query counts are unchanged even for a
short last group. The new module only rehouses these definitions.

TreeDiv imports TreeDigits. TreePrf retains TreeDiv and adds
TreeGroups. TreeCoef continues to import TreePrf. Restore TreeCoef
explicitly at TreeCoefRun. TreeTerms, TreeHash, ImagesBias and
LeafValues2752 use TreeGroups. The coefficient execution stack
still has the machine proofs. The other clients keep the arithmetic
and query terms. The scan partner's half_lt takes a machine state,
address and index, a different declaration from TreeDiv.half_lt.

Run `python3 -I -B docs/reduction/scripts/TreeGroups2752.py DIR REPORT`
with the TreeTerms inputs. The 14 lines have SHA256
`f9c52eb1eccc9f3adab3e8e57f3d10968476854a57435005188b5e34de03f41a`.
The seven TreeTerms edges in the model represent one physical
import. The other three are direct. Subtract both new files and
all four import increases from the 40,140 support bytes removed.
Check both paths and the final linked roots.
