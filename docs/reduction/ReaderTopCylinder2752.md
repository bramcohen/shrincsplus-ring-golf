# HT3 successful cylinders from the two scan passes

This completes the upper comparison of ReaderStepCensus §4.2.1.2.1
with ReaderPaidCylinder2752. Work in Uniform2752.Reuse.Mask.LogRows,
with classical membership. The triples are fixed parameters. Only
the fullPass search is included in this cylinder. The chain placement
must separately identify the triples at a physical launch.

## 1. The reachable joins

Use the following opens and statements.

```lean
open ShrincsGolf OracleComp Alias29.Shortage
open Alias29.U2754.Images
open Alias29.Images.FieldTree (Node)
open Alias29.U2752.PacketClassifier (classifyQuery)
open Alias29.U2752.Top (tipQuery joinQuery fullPass)
open Uniform2752.Asked (calls)
open Uniform2752.KeyTreeSep (QAll)

def inTop (q : Query) := q.1 = 0 ∧ topPacket (classifyQuery q)

theorem tip_in (j n : ℕ) (v : Node × Node × Node) :
    inTop (tipQuery j n v)

theorem join_in (j : ℕ) (lo : 2 ≤ j) (hi : j < 412) (a b : Node) :
    inTop (joinQuery j a b)

theorem pass_in (T : List (Node × Node × Node)) :
    QAll inTop (fullPass T)
```

**Counterexample to the unrestricted ScanQueries premise.**
joinQuery 1 0 0 has idx1 = 0, idx2 = 8 and zero high mask.
Its header is 0x80003200, so classify_mk gives pkMerge.
Consequently ScanQueries inTop is false. The use of 1 by fillP
does not issue this join. It runs child searches and queues pairs.

For tip_in replace leafOf j and n by their remainders modulo
4096 and 128 respectively. This is an equality of queries by
wireCircuit, packHdr0 and Nat.mod_mod, since those fields occur
only in the header. Apply classify_circuit at kind 1, layer 3,
tree zero, idx2 zero. hiMaskOf_lt_pow on three nodes gives < 8,
and the kind-2 exception premise is vacuous. The result is
htLeafFirst 3 0 at the reduced index. For join_in use kind 2
and hiMaskOf_lt_pow on two nodes. The first index is at most j,
and 1 ≤ Nat.log2 j by monotonicity from 2. Thus the second index
8 - Nat.log2 j is at most 7, excluding the exception regardless
of mask. The result is htMerkle 3 0. In both proofs q.1 = 0
by reduction.

For pass_in specialize the proof of SignLogKeyFirst2752.word_next
to u = shape f j with 2 ≤ j, generalizing j and the input state.
At f zero it is a tip. At successor split j < 412. In the negative
branch use tip_in as at zero, including arbitrary current es.length.
In the positive branch the recursive calls at 2*j and 2*j+1
meet the lower bound. Supply them to word_fill. The only branch
issuing askP has the present j and therefore join_in by the split.
All other branches are pure. Apply word_fill at 1 with these
two results at (9,2) and (9,3) as in word_first.

For SignLogKeyRecovery2752 repeat word_askB, word_more and word_use
at fixed 2 ≤ j < 412. Each continuation retains j. In word_node
assume only 2 ≤ j. Its branch at j ≥ 412 uses tip_in throughout
tipsB, and the other supplies j < 412 to both preceding recursions.
word_down at successor calls batchNode at n+2, so requires no
additional premise. Finish by word_recover and the case split in
scan_queries. These are structural inductions over the existing
programs, including all retry paths and both terminal results.

## 2. Cylinder and raw labels

Use the following in addition. The top label is read at the
decoded state d of Launch, before the row-specific descent.

```lean
open RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan (HT3)
open Alias29.U2752.Top.Mem.SignerHeap (inputLeaves)
open Alias29.U2752.SignerLog.Scan.TargetStages.Retry (A5)
variable {D : Finset Query}

def scanInput (t : Tri 3) : List (Node × Node × Node) :=
  List.ofFn fun i : Fin (leaves 3) =>
    (BitVec.ofNat 129 (t i 0).val, BitVec.ofNat 129 (t i 1).val,
      BitVec.ofNat 129 (t i 2).val)

def topRead (t : Tri 3) (h : Hash) (j : J_HT3 D) : Option Ans :=
  if j.val.val ∈ calls h (fullPass (scanInput t))
  then some (h j.val.val) else none

def topHit (t : Tri 3) (r : J_HT3 D → Option Ans) (b : Opp 3) :=
  ∃ (x : A5.Paid) (d w : MachineState), A5.Launch x d w ∧
    inputLeaves x.h x.sk = scanInput t ∧ r = topRead t x.h ∧
    ∀ i, (b i).val = HT3.label d i.val

theorem top_common (hb : Bank.book ⊆ D) (t : Tri 3)
    (r s : J_HT3 D → Option Ans) (b c : Opp 3)
    (left : topHit t r b) (right : topHit t s c)
    (compat : ∀ j x y, r j = some x → s j = some y → x = y) :
    r = s ∧ b = c
```

Open both witnesses. Put A = fullPass (scanInput t). Every q in
calls h A lies in the footprint by Asked.calls_subset_footprint.
Apply footprint_of_qall with pass_in. Thus there is a cell
⟨⟨q,hb (Bank.included first)⟩,second⟩ using the two fields of
inTop. For q occurring on both runs use compat at this cell,
reducing both conditionals. This gives x.h q = y.h q.

Glue the two hashes by taking x.h on calls x.h A and y.h elsewhere.
The preceding equality makes this hash agree with each on its
own list. Asked.eval_on_calls gives equality of both fullPass
results. For list equality use the same lemma with conclusion
calls g A = calls h A and the same agreement premise. Its proof
by OracleComp.inductionOn returns rfl at pure and rewrites the
common head reply at query_bind, then uses congrArg (List.cons q)
on the induction hypothesis at that reply with tail membership.
Apply it twice to the glued hash. Now r = s by funext and the
common membership test, using compat's consequence above.

Take a from SignerHeap.answer_root x.top. Rewrite the two
inputLeaves equalities to transfer this exact result some a to y.
In ReaderUpperAcross2752 §§6–8 use selectedTop for both launches
and the strong induction there for every index 2 ≤ j < 824.
It compares the low and high words at index j in the two decoded
states, including at the sibling of any chosen i by
HT3.sibling_bounds. This part of the proof uses no equality of
places. Stop before specializing i to the requested row in
targetAcross. Unfold HT3.label and rewrite the two words, then
use the two topHit equations, Fin.ext and funext. Comparing only
the narrowed public key pair would lose the two subtrees.

## 3. Physical selection

```lean
def topCyl (hb : Bank.book ⊆ D) (t : Tri 3) : Cylinders (J_HT3 D) 3 :=
  ⟨topHit t,top_common hb t⟩

theorem top_covers (hb : Bank.book ⊆ D) (t : Tri 3)
    {x : A5.Paid} {d w : MachineState} (launch : A5.Launch x d w)
    (tagged : inputLeaves x.h x.sk = scanInput t)
    (v : J_HT3 D → Ans)
    (agree : ∀ j, j.val.val ∈ calls x.h (fullPass (scanInput t)) →
      v j = x.h j.val.val) :
    ∃ b, (topCyl hb t).select v = some b ∧
      (w.getMem 0x18f0).toNat = (b x.p.2.2.2).val % 55304
```

Define b i with value HT3.label d i.val. Each is below 2^128 by
expanding HT3.value and using the two 64-bit bounds. Use topRead
for r. The success proof is the given witness and reflexivities.
For matchesBlock split on membership and apply agree or contradiction.
Use Cylinders.select_of_success. Rewrite launch.top.target and
the definition of HT3.word. Reduction from the word is exact
since the remainder is below 55304. This is the requested outCarry
at level 3.

For rec3 set t = tau hb 3 0 y. The tagged premise uses the actual
terminal values of chains 19, 20, 21. Given equality of their final
reply projections to t, chainNodeOf is exactly BitVec.ofNat 129
of project by the extraction formula for bits 0..120 and 128..191,
HI_A = 131 and commutativity of multiplication. In Top2752Leaves,
induct on chain length to see that a positive length ending with
that query has this last node (at length one reduce the singleton
tail, otherwise the tail is nonempty). Induct on chains to read
the three positions in endpoints and on walk to read each of the
412 rows in order, then use List.ext_getElem on triples and scanInput.
All three widths are 43 so the last step is 41. This argument
requires actual placement at the dynamic query, not just membership
of the distinguished endpoint in the fixed set. Likewise agree
is needed only for the scan calls, not for the builder or all
outside answers.
