# Exact indexed packets for all four reader layers

## Proposed Lean statements

On main `932286bf3` use Uniform2752ReaderPlaceLayers and
Uniform2754ImagesFill. The types below are transcription targets.
The statement is about the actual `allSched` defined there.
[R7 §2](ReaderPhysicalPlaces2752.md) takes r in address order. For
a packed RawTable ρ substitute `scatter ρ`. In particular, the zero
case below means zero **words** and keeps the actual call counts.

~~~lean
namespace Uniform2752.Reader.Indexed
open ShrincsGolf OracleComp
open Alias29.Images.FieldTree
open Alias29.Images.Tree (htN seed128)
open Alias29.U2754.Images (Address Packet trees request RawTable scatter)
open Uniform2752.Reader.Program
open Uniform2752.Reader.PlaceLayers
open scoped Classical
noncomputable section

abbrev Ans := BitVec 256
abbrev Words := ℕ → Ans
abbrev Raw := Address → Ans
abbrev Tab := Query → Ans

structure Ix where
  l : ℕ
  t : ℕ
  i : ℕ
  c : ℕ
  s : ℕ
  hl : l < 4
  ht : t < treesL l
  hi : i < htN l
  hc : c < chainsL l
  hs : s + 1 < widthL l c

def Ix.num (a : Ix) := idxL a.l a.t a.i a.c a.s

theorem number : Function.Injective Ix.num ∧
    ∀ k, (∃ a : Ix, a.num = k) ↔ k < total

def co (r : Raw) (l t i : ℕ) : List ℕ :=
  if h : l < 4 then
    if u : t < trees ⟨l,h⟩ then
      if v : i / 12 < nGrps l then
        let p : Packet := ⟨⟨l,h⟩, ⟨t,u⟩, ⟨i/12,v⟩⟩
        coefsOf (grpCoefs l (i/12))
          (joinAns (List.ofFn (fun j : Fin (grpCalls l (i/12)) => r ⟨p,j⟩)))
      else []
    else []
  else []

def X (r : Raw) (w : Words) (l t i c : ℕ) : ℕ → Node
  | 0 => startOf (co r l t i) i c
  | s+1 => chainNodeOf (w (idxL l t i c s))

def ends (r : Raw) (w : Words) (l t i c : ℕ) : List Node :=
  (List.range c).map (fun b => X r w l t i b (widthL l b - 1))

def packet (r : Raw) (w : Words) (a : Ix) : Query :=
  stepL a.l a.t a.i a.c a.s (ends r w a.l a.t a.i a.c)
    (X r w a.l a.t a.i a.c a.s)

def P (r : Raw) (w : Words) (k : ℕ) : Query :=
  if h : ∃ a : Ix, a.num = k then packet r w (Classical.choose h)
  else stepL 3 0 0 0 0 [] 0

def Reads (sk : SecretKey) (x : Tab) (r : Raw) : Prop :=
  ∀ a, x (request (seed128 sk) a) = r a

def Seen (sk : SecretKey) (x : Tab) (q : Query) : Prop :=
  q ∈ queryList x (allTrees sk)

theorem seenClass (sk : SecretKey) (x : Tab) (q : Query) (k : ℕ)
    (hc : cls q = some k) :
    Seen sk x q ↔ k < total ∧ (allSched sk).tp k x = q

theorem trace (sk : SecretKey) (x : Tab) (r : Raw) (w : Words)
    (prf : Reads sk x r)
    (hit : ∀ a : Ix, Seen sk x (packet r w a) →
      x (packet r w a) = w a.num) :
    ∀ a : Ix, Seen sk x (packet r w a)

theorem exact_tp (sk : SecretKey) (x : Tab) (r : Raw) (w : Words)
    (prf : Reads sk x r)
    (replies : ∀ k < total, x ((allSched sk).tp k x) = w k) :
    ∀ k, (allSched sk).tp k x = P r w k

theorem exact_d0 (sk : SecretKey) :
    (allSched sk).d0 = P (fun _ => 0) (fun _ => 0)

def placed (sk : SecretKey) (y : Tab) : Tab :=
  (allSched sk).placeUpTo (allSched sk).n y

theorem physical (sk : SecretKey) (y : Tab) (ρ : RawTable)
    (prf : Reads sk y (scatter ρ)) :
    ∀ k, (allSched sk).tp k (placed sk y) =
      P (scatter ρ) (fun j => y (P (fun _ => 0) (fun _ => 0) j)) k

theorem edited (sk : SecretKey) (x : Tab) (r : Raw) (w : Words)
    (prf : Reads sk x r)
    (keep : ∀ k < total, x (P r w k) = w k) :
    ∀ k, (allSched sk).tp k x = P r w k

end
end Uniform2752.Reader.Indexed
~~~

The useful strengthening is trace. The answer premise is needed only
**after** the head request has been shown to occur. Thus the same proof
accepts either replies at true packets or replies at specified packets.
In particular edited does not quantify over arbitrary unasked cells of
an entire classified header.

## Number and occurrence

For fixed l, offL 0 (with layer argument implicit) is 0. By offL_succ,
the gap to the next offset is widthL l c−1, one of 41,42,53. Thus for
c < chainsL l the half-open intervals from offL l c to offL l (c+1)
partition [0,perLeaf l). For an offset u in this range, choose the
least b ≤ chainsL l with u < offL l b. It exists at the last endpoint,
is positive, and c=b−1 gives the unique interval. Its residual s has
s+1 < widthL l c. This proves the within-leaf inverse even at the
first HT3 chain, whose last query has s=40.

The four half-open layer intervals begin at start 3,2,1,0 in that order.
By unfolding start and treesL their successive right endpoints are
start 2, start 1, start 0 and total. Each length is treesL l · perTree l.
For k in one, divide k−start l by perTree l, obtaining t and remainder.
Divide that remainder by perLeaf l, obtaining i and u. Both divisors
are positive by the offset gaps, chainsL ≥ 21 and htN > 0. The bounds
on t and i follow from the two product lengths, including
perTree l = htN l · perLeaf l. Apply the interval inverse above.
The two division algorithms and commutativity of multiplication rebuild
idxL. Conversely any Ix gives exactly these remainders and lies in the
claimed interval. Uniqueness of the divisions, offset inverse and proof
irrelevance give number. In particular P r w a.num = packet r w a by
Classical.choose_spec and injectivity. For k ≥ total P uses precisely
the default of allSched.

For seenClass write L = classified cls (queryList x (allTrees sk)).
By good_all the unfiltered list is Ordered from zero and L.length=total.
Membership of q and hc give q ∈ L by List.mem_filter. Pick an index j
with L[j]? = some q. By ordered_get its class is some (0+j), hence
j=k. Now allSched_tp and kth give the desired equality. Conversely
the bounded kth is an element of L and hence of the unfiltered list.
This argument uses the order theorem only once. No alignment of two
adaptive executions or assumption about unused cells is needed.

## Trace proof by evaluation inside a containing list

Fix x and abbreviate queryList x by Q and evalWithAnswerFn x by E.
For a subprogram b use the invariant

    Inside b := ∀ q ∈ Q b, Seen sk x q.

From Inside (b >>= f), queryList_bind gives Inside b and Inside
(f (E b)) by the two append inclusions. For a head query with continuation
it gives Seen of the head and Inside of the continuation at its **actual**
answer. Rewrite E of a bind by evalWithAnswerFn_bind. These rules also
apply when the bind discards its first result. Initialize by identity
on allTrees. They allow induction on remaining counts with no offset
in the ambient list.

### Refresh

For valid l,t,i, trees ⟨l,hl⟩ = treesL l by four cases. From
i < htN l get i/12 < (htN l+11)/12 = nGrps l by natural division.
Let g=i/12 and p be the packet in co. For any start b and remaining
count n with b+n ≤ grpCalls l g, the E value of seqM on the PRF
generator at n,b is the list of r ⟨p,b+j⟩ in increasing j < n
(with the bound proof in the Fin argument). At n=0 both are empty.
At n+1 the first call is request (seed128 sk) ⟨p,b⟩ definitionally.
Reads supplies its reply and the tail uses b+1,n. List.ofFn_succ
and b+(j+1)=b+1+j identify the two lists. Hence E of coefsM is
exactly co r l t i, in the order required by joinAns (first word
least significant). This includes short final groups. All these
requests are unclassified by cls_prfL.

### One chain

Fix legal l,t,i,c and use exactly ends r w l t i c as the auxiliary
list. Put T=widthL l c−1. At s+n=T start chainL at s with n steps
and node X r w l t i c s. Under Inside it returns the list of
X at s through s+n inclusive, and every specified query at steps
s ≤ u < s+n is Seen.

At n=0 the return is the singleton. At n+1, s<T makes the current
index a legal Ix. The first query is definitionally packet r w a
since stepL uses the supplied ordered endpoints and live node.
Inside therefore proves Seen of this packet **before** invoking hit.
Using hit, the next live node is chainNodeOf (w a.num), definitionally
X at s+1. The continuation inclusion gives Inside of the recursive call.
Apply induction at s+1,n and prepend the old node. For the occurrence
claim split u=s from s+1 ≤ u. The returned list is nonempty even in
the base case and its getLastD 0 is X at T, by the same induction.

### Chains, leaves, trees

At chainsLs with remaining b and initial c, keep c+b=chainsL l,
co r l t i and ends r w l t i c. The zero case has no required
occurrence. The successor case applies the preceding lemma at s=0.
The start argument is X at zero by definition. By List.range_succ
and map_append, appending the returned last node gives precisely
ends r w l t i (c+1). Apply induction to the next b chains with
this list. This proves all occurrences and all returned mark lists.
In particular pairL sees **every earlier final node in order**, so
its scheduled pair is fixed even for repeated labels and padding.
The c=0 instance has the empty initial list as required by leafL.

For walkL at i with k remaining use i+k=htN l and the input condition
i%12 ≠ 0 → carried = co r l t i. It is vacuous at i=0. At a successor,
refreshL either evaluates coefsM as above or returns this carried
list unchanged. The leaf result just proved applies. If (i+1)%12 ≠ 0,
the two group quotients are equal, so the refreshed list satisfies the
next invariant. If the next leaf would be out of range the remaining
walk is empty and requires no coefficient condition (formally guard the
input implication by k>0). Bind inclusion then gives all leaf occurrences.

For treeSeq generalize t with t+k=treesL l. The successor case gives
Inside of layerLeaves and Inside of the remaining sequence, since the
first result is discarded. Apply walkL at 0 and induction at t+1.
The four binds in allTrees give each layer at t=0. Select the desired
one by a.hl and then its tree, leaf, chain and step by the four bounds.
This proves trace.

## Consequences for placement

By cls_step, packet r w a has class some a.num for **any** r,w.
For exact_tp, derive hit from seenClass and replies at a.num. Apply
trace and then seenClass again to identify tp with packet. For any
k<total use number to choose a with a.num=k. For k≥total the classified
list length from good_all makes kth return the common default. For
edited, derive hit instead from keep and P r w a.num = packet r w a.
The remaining proof is identical. Thus there is no circular use of
the address being identified.

Unfold ofGood and ofProgram. The distinguished cell is kth on the
constant-zero table. Apply exact_tp with r and w both zero to obtain
exact_d0 by function extensionality. This does not assume startOf is
zero or that a zero reply gives a particular chain node.

For physical, placed_off on each request follows from allSched_cls,
wirePrfHt and cls_prfL. Hence Reads still holds. Apply all_placed to
obtain replies with w j = y ((allSched sk).d0 j), then use exact_d0.
For an installation on D, read_installed and gather_bij identify the
selected words with scatter ρ. On each in-range d0, hd0 gives a
classified query whereas every request has class none. Thus untouched
preserves its normalized word on installation. Outside total no word
is consulted. Later changes need preserve only the indexed requests
and the P words by edited.

This supplies the packet equality for the ideal schedule, including
unused HT0 trees. Relating a successful machine invocation to its
ideal leaf evaluation still uses the image trace specification. The
proof does not infer that specification from schedule ordering.
