# The physical owner seek invariant for S11

Statements for the capped image at 63a354e814, in the notation of
SignLogCapIssueTrace2752 and SignLogInstalledGridOwnerTrace2752. These
are paper specifications for transcription. Use the branch's
SignLogCode2752, in particular the jump at 0x79f0 and its two translates.
The uncapped image has different exhaustion behavior.

## Three changes to the proposed J

* For k=1 let the first right supplier match the only left record q.
  The store at 0x3c48 saves q+28, even when its contents are zero.
  On a zero status with credit remaining the next seek still has this
  nonzero cursor. Point.clear fails. Both banks have length one here,
  whereas floor(k/2)=0. Count committed suppliers by k+1 on resume.
* Two equal full tip replies at indices 0,1 set x26 to one and both
  flags to one (0x78d8). Nothing in the seek inputs excludes these
  replies. A zero status can resume with this bit still set. In
  particular Point.ctrl.twins cannot be a component of a general
  physical checkpoint. A successful status on pass zero tests this
  bit for veto. It does not retroactively justify assuming zero on
  every intermediate edge.
* At k=24499 with both banks now full and no further peer, the
  advance at 0x7864 gives 24500. Include that fresh checkpoint.
  Its descent sees a full left child, hence goes to failure. One
  can instead absorb this last descent into the preceding edge.

Use a local replacement for Point, keeping OwnerFrame and the trace
predicate B externally. No change to the good-event FirstPass theorems
is required. In particular do not instantiate Checkpoint.sweep's
universal continuation on arbitrary Boundary and Fixed states.

## Common data and the first two components

Read the Lean blocks consecutively. The ghost input u is the first
physical seek. Keep u fixed, including the menu rows. n i counts the
committed records in heap frame i. No count is read from a future
execution. All addresses in the definitions are byte addresses.

```lean
namespace Alias29.U2752.LogHeads.Bucket.Site.S11
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.Scan.Stores.OwnerOffer (Tree regs count query)
open Signer.Scan.Stores.OwnerOffer.Callback (Done Resume)
open Uniform2752.Digest (Place)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Signer.MenuChain (Triple load)
open ShrincsGolfCandidate.S2795.Wire (mkQuery)

abbrev M := MachineState
abbrev Counts := Nat → Nat
abbrev w (a : Nat) : Word := BitVec.ofNat 64 a
abbrev rd := Append.pointer
def height : Tree → Nat
  | .four => 4 | .five => 5 | .six => 6
def cap (l : Tree) (i : Nat) : Nat :=
  let cs : List Nat := match l with
    | .four => [0,12250,2640,1250,616]
    | .five => [0,12250,2640,1250,162,274]
    | .six => [0,12250,2640,1250,162,77,211]
  (cs[Nat.log2 i]?).getD 0
def md (l : Tree) (i : Nat) : Nat :=
  let ms : List Nat := match l with
    | .four => [128,512,512,256,0]
    | .five => [128,512,512,16,256,0]
    | .six => [128,512,512,16,16,256,0]
  (ms[Nat.log2 i]?).getD 0
def fr (i : Nat) := w (0x101000+64*i)
def start (l : Tree) (i : Nat) :=
  0x104000 + ((List.range i).map (fun j => 72*cap l j)).sum
def slot (l : Tree) (i j : Nat) := w (start l i + 32*j)
def lim (l : Tree) (i : Nat) := slot l i (cap l i)
def node (l : Tree) (i : Nat) := 2 ≤ i ∧ i < 2^(height l+1)
def area (l : Tree) (x : Word) :=
  ∃ i j, node l i ∧ j < cap l i ∧ x = slot l i j
def hdr (l : Tree) (i : Nat) :=
  let d := Nat.log2 i
  w (1536 + (height l-1-d)*2^28 + (i-2^d)*2^16)
def byteAt (s : M) (a : Nat) := (s.getByte (w a)).toNat
def idx (u : M) (j b : Nat) := byteAt u (0xffb400+2*j+b)

def Ports (s : M) : Prop :=
  s.getReg .x2 = 0x18d0 ∧ s.getReg .x27 = 131 ∧
  s.getReg .x5 = 0 ∧ s.getReg .x10 = 0x2000 ∧
  s.getReg .x11 = 64 ∧ s.getReg .x12 = 0x2040 ∧
  s.getMem 0x2008 = s.getMem 4320 ∧ s.getMem 0x100008 = s.getMem 4320

def Installed (l : Tree) (u s : M) : Prop :=
  Pool (area l) ∧ s.getMem 4320 = u.getMem 4320 ∧
  s.getMem 5120 = u.getMem 5120 ∧
  byteAt u 5120 ≤ 7 ∧ byteAt u 5121 ≤ 7 ∧
  (∀ j < 1233, byteAt u (0xffb400+j) < 25) ∧
  (∀ j < 25, ∀ b < 2, idx u j b < 5) ∧
  (∀ q : Word, (0x44000 ≤ q.toNat ∧ q.toNat < 0x48000) ∨
      (0xffb400 ≤ q.toNat ∧ q.toNat < 0xffb8d8) →
      s.getMem q = u.getMem q) ∧
  ∀ i, 1 ≤ i → i < 2^(height l+1) →
    rd s (fr i) = slot l i 0 ∧ rd s (fr i+8) = lim l i ∧
    rd s (fr i+12) = w (md l i) ∧ rd s (fr i+20) = fr (i/2) ∧
    (if i < 2^height l then
       rd s (fr i+16) = fr (2*i) ∧ s.getMem (fr i+32) = hdr l i
     else rd s (fr i+16) = 0 ∧ rd s (fr i+40) = w (i-2^height l))
```

MOD is stored on the **parent** of the record being tagged. The root
has zero capacity and the first nonroot slot starts at 0x104000.
Keep 1233 table bytes as in SignMenuRun2752.Table, rounding the
frame interval up to a doubleword. Only 1232 are indexed here. The row interval contains 256
rows of 64 bytes. Carry the installed row projection bounds and
profile identity from the producer as fixed hypotheses on u and p.
Specifically each load at 0x44000+64r+32b for r<4·2^H and b<2
represents lo + 2^64 mid + 2^128 hi below 131·2^121, and
H = 1 + OwnerPath.top (PathWire.owner (PathWire.profile p)).
The byte and address reads in these blocks use the little-endian word
conventions of SignMenuMiss2752.
Pool follows by summing the disjoint 72C regions. Capacity zero
contributes no slots. In particular the maximum sum of capacities
is 63620 and every slot fits below 0x800000.

One more producer obligation even before the first leaf is formed is
Opening.choices. These are **HT0** alternatives at 0x800000, not
the two menu inputs. Carry the following separately, including when
the tree is empty. Neither the menu calculation nor the address
bounds imply this condition.

```lean
open Signer.Scan
def Choices (s : M) : Prop :=
  ∀ j d, (OwnerCodec.bytes (Reveal.lowerValue s (OwnerFinish.bank j d))).toNat
    < 2^121 * 131
```

## Suspension on finite arrays

For internal i the pair (a,b) denotes the left and right **indices**.
A half-step t scans t/2+(t%2) opposite entries. During the scan r
counts all inspected positions, including nonmatches. A parked frame
has just emitted its last match, so r is positive and that last slot
matched. Filter stored tags, even for equal payloads at different
positions. No global output list or distinctness condition occurs.

```lean
def tag (l : Tree) (s : M) (i j : Nat) := rd s (slot l i j+24)
def opp (i t : Nat) := 2*i+1-t%2
def widthAt (t : Nat) := (t+1)/2
def orient (t r : Nat) : Nat × Nat :=
  if t%2 = 0 then (t/2,r) else (r,t/2)
def agrees (l : Tree) (s : M) (i : Nat) (ab : Nat × Nat) :=
  tag l s (2*i) ab.1 == tag l s (2*i+1) ab.2
def batch (l : Tree) (s : M) (i t r : Nat) :=
  ((List.range r).map (orient t)).filter (agrees l s i)
def emitted (l : Tree) (s : M) (i t r : Nat) :=
  (List.range t).flatMap (fun a => batch l s i a (widthAt a)) ++
    batch l s i t r
def sizes (n : Counts) (i k : Nat) :=
  n (2*i) = (k+1)/2 ∧ n (2*i+1) = k/2
def linked (l : Tree) (s : M) (i j : Nat) (ab : Nat × Nat) :=
  rd s (slot l i j+16) = slot l (2*i) ab.1 ∧
  rd s (slot l i j+20) = slot l (2*i+1) ab.2
def matchesAt (l : Tree) (s : M) (n : Counts) (i t r : Nat) :=
  let es := emitted l s i t r
  es.length = n i ∧ ∀ j ab, es[j]? = some ab → linked l s i j ab
def parked (l : Tree) (s : M) (n : Counts) (i : Nat) :=
  (n i = 0 ∧ sizes n i 0 ∧ rd s (fr i+24) = 0 ∧ rd s (fr i+28) = 0) ∨
  ∃ t r : Nat, sizes n i (t+1) ∧ r < widthAt t ∧
    agrees l s i (orient t r) = true ∧
    rd s (fr i+24) = w t ∧ rd s (fr i+28) = slot l (opp i t) (r+1) ∧
    matchesAt l s n i t (r+1)
def Suspended (l : Tree) (n : Counts) (s : M) :=
  ∀ i, node l i → n i ≤ cap l i ∧ rd s (fr i+4) = slot l i (n i) ∧
    (i < 2^height l → parked l s n i)
```

Use a stack of holes during descent. Here are the predicates to
substitute for parked at each active internal frame. A waiting
parent is indexed by t, and the recursive call on its supplier
keeps the supplier's own count fixed until the return commit.

```lean
def waiting (l : Tree) (s : M) (n : Counts) (i t : Nat) :=
  sizes n i t ∧ matchesAt l s n i t 0 ∧
  rd s (fr i+24) = w t ∧ rd s (fr i+28) = 0
def scanning (l : Tree) (s : M) (n : Counts) (i t r : Nat) :=
  sizes n i (t+1) ∧ matchesAt l s n i t r ∧ r ≤ widthAt t ∧
  rd s (fr i+24) = w t ∧
  s.getReg .x16 = slot l (opp i t) r ∧
  s.getReg .x20 = slot l (2*i+t%2) (t/2) ∧
  s.getReg .x22 = slot l (opp i t) (widthAt t)
```

Use scanning at the comparison after the nonroot dispatch. The saved
CUR can lag x16 on a mismatch. On descent push (i,t) with waiting,
next frame 2i+t%2. On return pop it. The caller chain is unique by
integer division by two. A parked resume reloads r+1 from its saved
address, bypassing descent. An empty park gives waiting at t=0.
The identities for List.range_succ and filter give

    emitted(t,r+1) = emitted(t,r) ++ [orient(t,r)]   on equality
                   = emitted(t,r)                   on mismatch
    emitted(t,widthAt t) = emitted(t+1,0).

Hence a scan miss increments r, exhaustion writes t+1 and zero and
gives waiting, and a hit saves the advanced address, writes exactly
the next linked pair and gives parked upon commit. For the suspended
ancestors every inspected child index is strictly below its old count,
so later appends do not change the filters. The root uses the distinct
bank cursor below.

## Physical banks

```lean
def entries (l : Tree) (n : Counts) (i : Nat) :=
  (List.range (n i)).map (slot l i)
def chainAt (l : Tree) (s : M) (n : Counts) (i : Nat) (z : Word) :=
  (entries l n i).filter (fun q => rd s (q+24) == z)
def Banks (l : Tree) (p : Place) (n : Counts) (k : Nat) (s : M) :=
  sizes n 1 k ∧ ∀ b : Bool,
    let i := if b then 2 else 3
    ∃ (xs : List RowLabel) (ds : Fin 128 → Word),
      List.Forall₂ (Record s) (entries l n i) xs ∧
      Planted (area l) l p s b xs (lim l i)
        (fun z => chainAt l s n i (w z.val)) ds ∧
      ∀ z : Fin 128, (chainAt l s n i (w z.val)).length ≤ 256
```

On an append inspect the actual chain. At a duplicate or a 256th
unequal old element the branch to 0x3ca8 returns to failure. With
255 old mismatches the next null still succeeds. Append to the
terminal cell only on success. Filter-snoc and the tag equation below
give exactly the new chain and group, with terminal slot+28. Its
LinkCell follows from area. Distinct terminal cells follow from the
disjoint slots and heads, using half-word separation on a shared
doubleword. The old forest only reads the first three doublewords
of slots. The new record supplies the new tree. This proves Banks at
k+1, even if a deeper twin bit is set.

## Cache and record equations

```lean
def quarter (o b e a : Nat) := w (0x80000+8192*o+64*(5*(2*b+e)+a))
def half (o b k : Nat) := w (0x80000+8192*o+64*(20+25*b+k))
def chainVal (h : Hash) (u : M) (base d a : Nat) (x y : Triple) :=
  let z := (u.getMem 4320 <<< (8 : Nat)) ||| 231
  Signer.MenuChain.walk h z base d 7
    (Signer.MenuChain.absorb h z (Signer.MenuChain.pairTag base a) x y)
def qval (h : Hash) (u : M) (o b e a : Nat) :=
  let r := 4*o+2*b+e
  let x := w (0x44000+64*r)
  chainVal h u (2^26+256+r*2^14) (byteAt u 5121) a
    (load u x) (load u (x+32))
def hval (h : Hash) (u : M) (o b k : Nat) :=
  let q := fun e => (qval h u o b e (idx u k e)).1
  chainVal h u (256+o*2^15+b*2^14) (byteAt u 5120) 0 (q 0) (q 1)
def hot (s : M) (x : Word) := s.getMem (x+56) ≠ 0
def holdsVal (s : M) (x : Word) (v : Triple × Triple) :=
  load s x = v.1 ∧ load s (x+24) = v.2
def Cache (l : Tree) (h : Hash) (u s : M) :=
  ∀ o < 2^height l, ∀ b < 2,
    (∀ e < 2, ∀ a < 5, let x := quarter o b e a;
      hot s x → rd s (x+48) = w a ∧ holdsVal s x (qval h u o b e a)) ∧
    (∀ k < 25, let x := half o b k;
      hot s x → holdsVal s x (hval h u o b k) ∧
        ∀ e < 2, let y := quarter o b e (idx u k e);
          rd s (x+w (48+4*e)) = y ∧ hot s y)

def digest (h : Hash) (a b c d e f : Word) :=
  let z := h (mkQuery 1 le_rfl (fun (i : Nat) => match i with
    | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | 5 => f | _ => 0))
  z.toNat % 2^120 + 2^120 * ((z.extractLsb' 128 64).toNat % 131)
def valueAt (s : M) (x : Word) :=
  (s.getMem x).toNat + 2^64 * (s.getMem (x+8)).toNat
def tipEq (h : Hash) (u s : M) (o j : Nat) (x : Word) :=
  let v := fun b => (hval h u o b (idx u j b)).1
  let a := v 0
  let b := v 1
  (∀ c < 2, let y := half o c (idx u j c);
    rd s (x+w (16+4*c)) = y ∧ hot s y) ∧
  valueAt s x = digest h (0x500 ||| (a.hi <<< (40 : Nat)) ||| (b.hi <<< (41 : Nat)))
    (u.getMem 4320 ||| w (o*2^48)) a.lo a.mid b.lo b.mid
def joinEq (l : Tree) (h : Hash) (u s : M) (n : Counts) (i j : Nat) :=
  ∃ a < n (2*i), ∃ b < n (2*i+1),
    linked l s i j (a,b) ∧ agrees l s i (a,b) = true ∧
    let x := slot l (2*i) a
    let y := slot l (2*i+1) b
    valueAt s (slot l i j) = digest h (hdr l i) (u.getMem 4320)
      (s.getMem x) (s.getMem (x+8)) (s.getMem y) (s.getMem (y+8))
def Trees (l : Tree) (h : Hash) (u : M) (n : Counts) (s : M) :=
  ∀ i, node l i → ∀ j < n i,
    let x := slot l i j
    let d := height l - Nat.log2 i
    EntryTree s d x ∧ Allocated (area l) s d x ∧
    tag l s i j = w (valueAt s x % md l (i/2)) ∧
    (if i < 2^height l then joinEq l h u s n i j
     else tipEq h u s (i-2^height l) j x)
```

A cold quarter uses a 32-bit nonce store. Do not require the unused
upper half to be zero. A cold half installs both links before becoming
hot. The slot numbers 0…19 and 20…69 are disjoint, with no wrap to
the next owner. MenuChain.spec unfolds to chainVal at the corresponding
arguments. Its Done.root, mark, links and flag establish the new
implication. A hit writes nothing to the hit slot. Induct across both
sides, maintaining all old hot records, including pointed-to quarters.
The temporary state after an individual store need not have Ports.
The restore at 0x6ff4 and the saved registers give Ports on return.

For a tip the selected halves are therefore hot at their actual
addresses. The hi fields are single bits by unpack. Both marks satisfy
the 121-bit projection bound since every result of walk comes from
one of its projected inputs. Together with Choices and the quarter
nonce this proves the Opening fields. Use the installed path selectors
for MenuLinks. For a join use the parked pair just produced, with
children at height one less. In both cases digest is strictly below
131·2^120 and hence below 2^128. The parent modulus divides 2^64,
so the stored low-limb residue (low byte at tips) is exact. Apply
EntryTree.leaf or .join and the Allocated recursion. During extensions
reconstruct the old leaves from their hot records and Choices, then
the old joins by height. TreeFrame on all future slots would fail
during allocation.

## Actual twin flags

```lean
def duplicateAt (l : Tree) (s : M) (n : Counts) (i j : Nat) :=
  ∃ a < n i, a ≠ j ∧ valueAt s (slot l i a) = valueAt s (slot l i j)
def decideTwin (l : Tree) (s : M) (n : Counts) (i j : Nat) :=
  (List.range (n i)).any (fun a =>
    a != j && valueAt s (slot l i a) == valueAt s (slot l i j))
def Twins (l : Tree) (n : Counts) (s : M) :=
  (∀ i, node l i → ∀ j < n i,
    if i < 4 then ¬ duplicateAt l s n i j
    else rd s (slot l i j+28) =
      (if decideTwin l s n i j then 1 else 0)) ∧
  (s.getReg .x26 = 0 ∨ s.getReg .x26 = 1) ∧
  (s.getReg .x26 = 1 ↔ ∃ i, node l i ∧ 4 ≤ i ∧
    ∃ j < n i, duplicateAt l s n i j)
```


At depth one +28 is a link. Equality implies equal tag, so a successful
append cannot repeat an old full value. Deeper down the two-limb scan
marks the first equal slot and the new slot. If another old slot also
equals the new one, it already had a duplicate before this scan.
This proves both directions of the flag equation even for three
equal values. No operation on this pass clears a set x26.

## Move statements

These are propositions to prove, universally closed by the displayed
parameters. The common frame omits the root STEP/CUR word so it also
applies to routing and advance. Active allocations use the extension
arguments above, not equality of future slots.

```lean
def Keep (s t : M) :=
  Fixed s t ∧
  (∀ q : Word, 0x101000 ≤ q.toNat → q ≠ 0x101058 → t.getMem q = s.getMem q) ∧
  (∀ q : Word, 0x44000 ≤ q.toNat → q.toNat < 0x48000 → t.getMem q = s.getMem q) ∧
  t.getMem 0x100008 = s.getMem 0x100008 ∧ t.getReg .x26 = s.getReg .x26

def ports_move (s t : M) : Prop :=
  Ports s → Keep s t →
  t.getReg .x2 = s.getReg .x2 → t.getReg .x27 = s.getReg .x27 →
  t.getReg .x5 = 0 → t.getReg .x10 = 0x2000 →
  t.getReg .x11 = 64 → t.getReg .x12 = 0x2040 →
  t.getMem 0x2008 = s.getMem 0x100008 → Ports t
def installed_move (l : Tree) (u s t : M) : Prop :=
  Installed l u s → Keep s t → Installed l u t
def suspended_move (l : Tree) (n : Counts) (s t : M) : Prop :=
  Suspended l n s → Keep s t → Suspended l n t
def banks_move (l : Tree) (p : Place) (n : Counts) (k : Nat) (s t : M) : Prop :=
  Pool (area l) → Banks l p n k s → Keep s t → Banks l p n k t
def cache_move (l : Tree) (h : Hash) (u s t : M) : Prop :=
  Cache l h u s → Keep s t → Cache l h u t
def trees_move (l : Tree) (h : Hash) (u : M) (n : Counts) (s t : M) : Prop :=
  Pool (area l) → Suspended l n s → Trees l h u n s → Keep s t → Trees l h u n t
def twins_move (l : Tree) (n : Counts) (s t : M) : Prop :=
  Suspended l n s → Twins l n s → Keep s t → Twins l n t
```

For suspended_move restrict the filter congruence to the ranges visited by each parked proof.
Indeed sizes bounds every visited index by the corresponding child
count. All relevant 32-bit reads reduce to equality at the aligned
doubleword. Installed reads neither half of the omitted word. Fixed
gives every cache word and all payloads, links, tags and flags, plus
Choices. Apply Fixed.framePool and TreeFrame.move to each tree and
each Planted forest. Apply Bank.move with FixedFrom 0x103ff8 supplied
by Keep, transporting the child LIMIT independently. The Record list
and the chainAt filters are unchanged. No Boundary.twins is needed.

## Root phases and callback

```lean
def supplier (l : Tree) (k : Nat) := slot l (2+k%2) (k/2)
def peers (l : Tree) (n : Counts) (k : Nat) (s : M) :=
  chainAt l s n (3-k%2) (rd s (supplier l k+24))
def consumed (l : Tree) (n : Counts) (k : Nat) (s : M) (q : Word) :=
  k < 24500 ∧ q ∈ peers l n k s ∧ rd s (fr 1+28) = q+28
def phase (l : Tree) (p : Place) (n : Counts) (k : Nat) (s : M) :=
  (k ≤ 24500 ∧ rd s (fr 1+28) = 0 ∧ Banks l p n k s) ∨
  (Banks l p n (k+1) s ∧ ∃ q, consumed l n k s q)
def core (l : Tree) (h : Hash) (u : M) (n : Counts) (k : Nat) (s : M) :=
  Ports s ∧ Installed l u s ∧ Choices s ∧ Suspended l n s ∧
  Cache l h u s ∧ Trees l h u n s ∧ Twins l n s ∧
  s.getReg .x4 = fr 1 ∧ s.getReg .x6 = fr 1 ∧ s.getReg .x7 = 0 ∧
  s.getReg .x3 = 0x100000 ∧ s.getMem 0x100000 = l.link ∧
  count s ≠ 0 ∧ Signer.OfferZero.Table s ∧ rd s (fr 1+24) = w k
def J (W : M → Prop) (l : Tree) (p : Place) (h : Hash) (u s : M) :=
  W s ∧ s.pc = l.seek ∧ ∃ n k, core l h u n k s ∧ phase l p n k s
def Offer (W : M → Prop) (l : Tree) (p : Place) (h : Hash) (u s : M) :=
  W s ∧ LogCap.OwnerPass.Ready l s ∧
  ∃ n k q, core l h u n k s ∧ Banks l p n (k+1) s ∧ consumed l n k s q ∧
    (s.getReg .x17,s.getReg .x18) =
      (if k%2 = 0 then (supplier l k,q) else (q,supplier l k))
def resume_move (W : M → Prop) (l : Tree) (p : Place) (h : Hash) (u s t : M) : Prop :=
  Offer W l p h u s → Done l s t (h (query s)) → Resume l s t →
  W t → J W l p h u t
end Alias29.U2752.LogHeads.Bucket.Site.S11
```

Instantiate W by the trace's F and B together, with B carrying the
physical provenance and static profile. For resume_move derive W t
separately by OwnerFrame.move using FrameWord.away and by moveB
using OwnerInputs. Keep the actual pad and credit through Done.pad
and Done.debit. Neither is a fixed word.

At installation take n constantly zero, k=0. Check static stores in
each row setup (including root), zero STEP/CUR, END at slot zero,
x26 cleared at 0x3be8 and both directories cleared in that helper.
Use the producer's initial cache flags or the corresponding warm
certificates. The head-clearing helper alone proves nothing about
cache flags. Instantiate empty directories with their own head
addresses as terminals. All tree and per-slot twin clauses are empty.

From fresh k<24500 descend with supplier parity k%2. At a full
nonroot frame the patched branch goes to failure. Otherwise use
the stack induction above. At depth one delay commit until the
successful append, then use sizes at k+1. From a resumed seek reload
the same supplier directly. In both cases the opposite size is
(k+1)/2. By Planted the chain starting at the tag head is peers.
Its slots are distinct by address even without a hypothesis on
payloads. Thus q in consumed uniquely splits that list as pre ++
[q] ++ rest. Use Chain.cons along pre and once at q. The chain at
q+28 is exactly rest. On fresh entry use the whole chain.

At 0x3c38 a null pointer advances STEP and clears CUR. The installed
banks already have sizes at the new index. A nonnull pointer q saves
q+28 and routes the oriented pair to l.base. Both slots are committed,
so their EntryTree.basic facts give Ready.pair. Apply the outer
Site.Trees.selection at the offer itself with memory equality rfl
and the fixed profile identity. The code up to l.base leaves the
ports intact. Search stores are confined to the stated heap, cache,
scratch and packet fields, so use the trace's moveF and moveB at
each completed edge. Collapse consecutive empty scans inside seek,
by induction on the remaining Arrived trace, until CallerExit or
Offer. Each recursive invocation consumes a positive ordinary or
HASH prefix and none contains a successful halt. At the depth-one
append rejection the return offset is based on the saved link after
the dispatch call. For example 0x79ac+0x270=0x7c1c. Retain the
caller frame there and through the zero return.

For resume_move, Done.frame gives Keep's memory clauses by Away
and exclusion of 0x2008. It also gives equality of the root word,
link and offer table. Done.snapshot gives x4, x6, x7, x26 and x27.
Done.base and Resume give the stack, control register, ports and
position copy, so ports_move applies. Resume.pc simplifies by pass
zero. For remaining credit, split Done.exit. Every non-resume case
has pc=l.link, distinct from l.seek by cases on l. The resume case
supplies the nonzero difference for Done.debit. Apply the other six
moves, retain the same q by equality of peers and the cursor word,
and use the second phase. This argument never assumes x20 survived
the callback. It is recomputed by the reload.

The bounded induction uses only the observed prefix on the given
trace. It needs no successful lists, no reserve bound and no claim
that every seek terminates independently of that trace.
