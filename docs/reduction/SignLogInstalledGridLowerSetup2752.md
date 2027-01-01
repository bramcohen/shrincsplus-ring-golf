# Capped lower searches at one common input

Transcription targets for R1 and A5. Source pin opus-c1-traversal
2a90ec48ee, paper pin main aed13914b. Names H₀, L₀, Source and
Side below are local notation. Use LogHeap.Logical and its Traverse
namespace. All machine paths are on SignerLog.image. This note
concerns HT2, HT1 and HT0. HT3 has a different search.

## 1. Expose the root, before first_run

There is a pc mismatch if one applies search_pair to the conclusion
of begin_search. LogHeap.First.pc is tipPC and First.frame points
to cut l. First.toReady forgets those facts but does not change
the pc or x4. Take the intermediate state **immediately after**
LogHeap.install in SignLogInstaller2752.setup_prefix. Its Exit.pc
is seekPC and its Exit.root says x4 = 0x92040 = addr 1. The later
first_run consumes the root descent and further read-only steps.
Do not charge or execute them twice.

Use the following constants on both sides. All unused function
arguments receive the same default, even though Realizes will
never inspect them.

    H₀.frame j = ⟨[], 0, 0⟩ for every natural j
    H₀.active = 1
    H₀.veto = false
    L₀ = ⟨0, 0, 0, 0, 0⟩
    I.tree = BitVec.ofNat 64 (tnum_l a)
    I.triple f k = BitVec.ofNat 64
      ((tri f (k / 3)).val / 2^(64 * (k % 3)))
        for f < leaves l, k < 9, and zero otherwise

This is the ordinary little-endian three-word representation of
each endpoint. In particular lane 2 retains bit 128. Use the
actual three stored words as the interface to the machine proof.
The producer for the formula must identify the high word including
its zero padding. An equality of masked low 128 bits will not do.

For a state s at resumePC, after the leaf builder, define

    Source l I s :=
      s.getMem 0xb2008 = I.tree ∧
      ∀ f < leaves l, ∀ k < 9,
        s.getMem (source f k) = I.triple f k

Equivalently, if proving setup first, assume equality on the two
displayed sets of words, define I from the first state on those
ranges and use zero elsewhere. The tnum and triple equations are
needed to apply this to R1. Matching two arbitrary Built witnesses
does not by itself establish the Source assumptions.

### Local setup lemma

    startSeek (l h I s)
      (pc : s.pc = resumePC l) (env : Environment l s)
      (zero : pad s = 0) (src : Source l I s) :
      ∃ t b, Prefix image h (stop l) s t b ∧
        TracePrefix h (stop l) s t b [] ∧
        b ≤ 10 + (403 + 74 * length l) ∧
        LogHeap.Ready l s t ∧ Environment l t ∧ pad t = 0 ∧
        AtSeek l I H₀ t

Use ports_prefix, keeping its ten-step empty trace and Ports.
Copy the two site exclusions one and free from setup_prefix and
use install (installed l) LogHeads.clearSite port.pc one free.
Keep the returned run, quiet proof q and Exit. Append q.sound h
to the port prefix and trace. Use the returned step and cycle
inequalities before adding the first_run allowance. Take
ready = LogHeap.prepare port exit. For Environment, compose
ready.state with env.state, use ready.mem at 0xb2000 for the
link, and apply ready.mem at every CountCell for env.tab.
Their bounds are [0x10000,0x40000). Use ready.mem at 0x18f8 for
the pad. This avoids requiring installed or installed_pad at a
First state. Exit.pc, Exit.root and 1 < count l give the last
three fields of AtSeek.

Construct AtSeek.real in declaration order as follows.

1. For each 1 ≤ j < count l put f = ready.read j lo hi.
   Static takes f.start, limit, modulus, left, parent, header,
   triple, out, used and stop. The tip guard on triple is unchanged.
   finish reduces to f.finish by recAddr at zero. The next two
   fields reduce to f.step and f.cur. room is zero ≤ capacity,
   root is reflexive and recs has an impossible slot index.
2. For chains let j be 2 or 3 and a < 128. tagged is empty.
   Use d = cell l j a and Chain.nil. Obtain the final Cleared
   proof from **exit.heap.cleared**, not Indexed.heap which
   moves the clearing to an intermediate memory. Put p = heads l j.
   By the six closed layout cases p is 8-aligned and lies in
   [0xb1000,0x300000]. Thus p+4a is a legal aligned four-byte
   access with no wrap. Its aligned word is slot p (a/2) and
   its byte offset is 4·(a%2). Apply Cleared.zero at a/2 < 64,
   using the corresponding side. Splitting on parity gives a
   zero low or high 32-bit projection, hence pointer = 0.
3. Each source address is between 0x80000 and 0x916f8 inclusive
   since f < 992 and k < 9. It lies below base 1 = 0x92040,
   hence Outside l, and differs from the two exceptional words.
   Apply ready.mem then src. For tree use ready.index then src.
4. Regs in order uses ready.state followed by env.state, control,
   mode, root, batch, packet, size, output, saved and radix of
   ready. The veto test reduces to zero. No equality on x28 or
   on any unused register is needed for this projection.

Shape l H₀ none holds separately. UpPath 1 u gives u ≤ 1.
The resume premise is impossible. Both child lengths, step,
quotient and remainder vanish, and made is false. Every cursor
antecedent and both root antecedents are false. For a pure R1
application take Inv H L = True. Every Books field then concludes
True and the initial invariant is trivial. This choice supplies
no numerical upper bound on the final ledger.

### Two starts

Apply startSeek twice with the same l and I. At this point even
different h are allowed because both setup traces are empty.
Specialize to a common h before using search_pair. Each side
also keeps its own caller frame. In particular preserve the saved
link at 0xb2000, tree at 0xb2008, actual target, digit and packed
position, and the table invariant via ready.mem. By ready.count
only the low 32 bits at 0xb2010 are reset to portOffers l.
Use the extractWord32_replaceWord32_same argument of
SignLogOfferStart2752.initial_slots with ready.count in place of
first.count. This gives credit l (HT2 1328199, HT1 1090041,
HT0 1100000). Do not equate the two full words. The resulting pair of AtSeek
proofs, H₀, L₀ and Shape are the common setup equality.

## 2. What search_pair still has to carry

At the pinned revision search_pair ends at missPC or matchedPC.
Neither pc is a caller return. It supplies the common abstract
iteration, ordered list trail and a step inequality on each side.
The physical endpoint disjunctions are separate. Here is a way
to synchronize them without adding an abstract stop tag.

* In PhaseReal's stopped clause strengthen the miss alternative
  by H.active ≠ 1. Carry the extra conjunct through stopped_out,
  search_det and search_pair (or give these strengthened siblings
  and project for existing clients). In det_seek_step the full
  branch has this fact by unfolding seekCase at hc. The first
  test at active = 1 can only choose row or descend. In
  det_match_step the failed Fresh branch already has a.two
  giving 2 ≤ H.active. Both miss successors retain H. These
  are the two miss constructors of succ. At the two root hits
  keep RootHit.act, which gives H.active = 1. Therefore mixed
  cases contradict equality of the final heap. The original
  miss disjunct alone does not assert this refinement.
* Keep a per-run frame in the phase proof. At every stable phase
  retain Environment, the saved 0xb2008 tree, pad, low count,
  the original safe caller cells (Preserved), the actual p's
  decoded header and its path witnesses. Include exact target,
  digit and shifted parent. Keep the strengthened post in the
  step rules before erasing memory equalities to Realizes.
  Books l Inv cannot express this machine-state assertion. It
  sees only H and L. In particular Realizes.tree is at 0x2008,
  whereas a resume reloads from 0xb2008.
* Require for each reachable heap the child-slot validity invariant.
  A committed tip carries its leaf number, nonce and two output
  words. Each committed join has two child indices strictly
  within the corresponding committed prefixes and the +16,+20
  fields are their recAddr projections. Retain matching tags
  and the first-list orientation. It is empty initially, extended
  with the two operands on matched/appended and retained by
  cursor and link writes. Use fresh-slot bounds before writing
  and never read the unused suffix at or above END. A callback
  restores the same live heap, not all scratch memory. This is
  needed for the selected subtree, beyond pointer equality.

### One round to the next seek or the caller

At both starts use equal c, pad, slots, a and I and the same H
with Shape l H none. Keep each local Side as just specified.
The desired paired statement returns two physical prefixes and
TracePrefix witnesses on the same list, concatenating trail with
either [] or [q], and one of the following joint outcomes.

1. Both return to resultPC l with x10 = 0.
2. Both return there with x10 = 1 and the same ordered pair and
   committed subtree. Keep the two selected trails for the
   respective actual caller coordinates.
3. There is one next heap H' with Shape l H' none, two AtSeek
   realizations with the same I, restored Side on each, equal
   new pad, and both slot counts exactly the old count minus one.

For a synchronized miss use the ordinary miss suffix. For a
synchronized RootHit use RootHit.same. Resolve the two addresses
to the occupied draw and tagged partner slots. The partner witness
in RootHit.partner uses tagged membership, and the draw index
step/2 is in range because root CUR is nonzero and Shape.drawn
includes one made entry. Use Realizes.recs on both sides to get
the four equal payload words. Keep the no-credit exit before the
HASH. With positive credit the query is exactly the following
eight words (SignUpperOfferHash, e = l+1).

    (mem[4328+8e] << 12) OR (4+256e)
    mem[4320] >> shift[e]
    left.lo, left.hi, right.lo, right.hi, 0, 0

The setup and judge shifts differ. Write the position as
u + 2^9 b + 2^19 c₀ + 2^28 d with u < 512, b < 992, c₀ < 512
and d < 412. The relevant triples are

| tree | setup tree | judge digit | judge parent |
| --- | --- | --- | --- |
| HT2 | pos >> 28 = d | d | pos >> 37 = 0 |
| HT1 | pos >> 19 = c₀ + 512d | c₀ | pos >> 28 = d |
| HT0 | pos >> 9 = b + 1024(c₀ + 512d) | b | pos >> 19 = c₀ + 512d |

Use the decoded digit equations at the stated offsets. In
particular the full 4320 words may differ. The parent shift
discards the different lower coordinates. The eight-word equation
and one-block length prove equality of q, without assuming that
other loads or dead packet contents agree.

At a common reply use equal target, parent, pad and the two count
table specifications to agree on drawn, index, decoded word,
screening, status and refusals. The credit test sees the same
low count. The veto test sees the same x7 and x26 by Regs.
Split before the result is weakened to End or Again. Patched
status four returns zero. Status one selects unless vetoed.
Status zero with the last credit returns zero. Otherwise restore
the snapshot, ports and 0x2008, retain the root cursor on the
consumed link and the live heap by the callback frame. Reuse the
RootHit shape at that cursor. The debit is natural subtraction
since count was positive. The new pad follows the refusal test.
Do not read unfilled digit output on a miss. Induct on the common
credit for outcome 3. A fresh zero ledger at each invocation
suffices for equality only.

For opp, recurse on every selected subtree from the common root
pair, using the occupied-child invariant and RecAt.left/right.
At a tip read lo and hi and use lo + 2^64·hi. This produces
the same function on *all* leaf coordinates. A single chosen
row only gives one evaluation of that function. When the two
callers choose different coordinates the two evaluations need
not be equal. The terminal report and caller memory remain local.

## 3. From one h to the R1 partial maps

Let r₁ and r₂ be the two *actual* finite answer maps of the
completed searches, including callbacks. Agreement on their
intersection defines a single extension h of their union. Assign
any default elsewhere. Prove the replay lemma separately on each
given trace, by induction on its actual instructions. At ordinary
steps the same state yields the same next state. A HASH request
of that trace lies in its own recorded domain, so h returns its
recorded value and the next state agrees as well. Stop at its
actual caller return. This preserves order and repeats, even though
the partial map records a repeated request once. No assumption
that the two original domains coincide has entered this proof.

Now apply the common-input argument above to these two replays.
Use the same installed stop test at each comparison. At residual
fuel zero TracePrefix gives the actual list, and Prefix gives the
actual state. To identify the return with the supplied execution,
use that the caller pc is a stop and that no earlier step passed
a stop. A path waiting at an earlier stop cannot accumulate the
positive remaining prefix length. This avoids identifying two
states merely because their pcs agree. The lists agree, hence the
domains agree, and the intersection hypothesis now identifies the
maps. The common outcome separates success from zero and uniquely
determines opp on success. This proves the desired cylinder
argument once the machine obligations in §§1–2 are supplied.

R1 starts *after* production of tri. If a larger trace includes
the builder, keep its calls as a separate prefix. Matching output
triples alone gives no equality of arbitrary builder histories.
For HT3 separately compare the top scan, including its recovery
pass, on common triples and common answers. No lower-layer result
here establishes that comparison.

### 3.1 A direct transcription using completed prefixes

For invocation i retain its original total hash hᵢ and start sᵢ.
Let C be the caller cut, tᵢ the terminal state, nᵢ the number of
steps and Zᵢ the ordered list of raw Query values. Take Prefix
image hᵢ C sᵢ tᵢ nᵢ and TracePrefix hᵢ C sᵢ tᵢ nᵢ Zᵢ with C tᵢ.
Put Dᵢ = Zᵢ.toFinset. The recorded map is the restriction of hᵢ
to precisely Dᵢ. If recorded in block coordinates, use the injective
map j ↦ (block a j).val from the fixed block to raw queries. By
coverage each query in either list has a preimage. For a common
query, injectivity equates the two preimages. Thus the intersection
hypothesis gives h₁ q = h₂ q whenever q ∈ Z₁ and q ∈ Z₂. Repetitions
in one list all refer to the same answer.

With classical membership define the total Hash by

    h q = if q ∈ Z₁ then h₁ q else h₂ q.

It extends the union, choosing the second original hash off the
union. On Z₁ simplify by membership. On Z₂ split membership in Z₁.
Use the preceding equality in the positive branch and reflexivity
in the negative branch. No equality between the two domains is
required at this point.

Fix either i. For arbitrary k put
P = selfRunUntil image C (k+nᵢ) sᵢ. TracePrefix at k gives
calls hᵢ P = Zᵢ because C tᵢ makes the suffix pure at every fuel
(split k into zero and successor). Rewrite by this equation to
obtain ∀ q ∈ calls hᵢ P, h q = hᵢ q. Apply both

* Uniform2752.Asked.eval_on_calls hᵢ h P from Uniform2752AskedReads,
* Uniform2752.Asked.calls_on_calls hᵢ h P from Uniform2752IssuedFrame.

The first transports observe, including steps. The second preserves
the ordered list including multiplicities. On the right sides of
Prefix and TracePrefix the residual execution at tᵢ is pure for
both hashes. Rewriting both sides therefore gives the same Prefix
and TracePrefix under h for every k. This argument applies to the
whole completed call. At a nonterminal internal cut one cannot
assume that arbitrary residual queries belong to the recorded list.

Apply the common-h comparison at the two original starts, retaining
their individual frames. When matching its completed run to the
transported one on side i use fuel max(nᵢ,n′ᵢ) and residuals equal
to that maximum minus the respective lengths. Both endpoints satisfy
C, so observe gives equality of the endpoints and lengths on that
side and calls gives equality of the two lists. No equality of the
two sides' execution times is needed. The comparison now gives
Z₁ = Z₂, equal returns and equal selected data on success. Apply
congrArg List.toFinset for the domains, substitute that equality
and use function extensionality with the intersection equation
for the maps. For two cylinders containing the same block assignment
the intersection equation follows by transitivity through that
assignment. A completed zero on this block versus a successful
cylinder would force equal returns, a contradiction.

## 4. Additional A5 obligations

1. At each actually paid visit derive the physical, base and
   chosen requests from startup and the retained retry frame.
   Use actual mark, message, seed and saved tree input. Carry
   the same applicable address and incoming target and the
   necessary input loads, not equality of all scratch. Show the
   stage prologue has empty trace. For the leaf builder compare
   the PRF and mark-to-HASH packets and carry the nine exported
   words by LowerLeafExport.Exported.words and its frame over
   later leaves. The chosen mark stores may differ. Keep each
   local path separately. This produces Source for the enlarged
   comparison. It is stronger than simply assuming equal tri.
2. Prove permission of **each** query, in addition to equality.
   For the heap use the queries function in SignLogHeapSearchDet2752.
   Only tip and matched phases emit, respectively tipCallsH
   and the singleton pairQuery. Check each first and repeat
   tip header and the join header with I.tree, then induct on
   trail. For the judge use the eight words in §2. Include the
   builder's WOTS addresses separately. Use the packet cases
   of SignLogAtRequestTraversal2752. Equal lists alone could
   contain a forbidden request on both sides.
3. Keep the two costs separately and the common ordered list,
   from setup through all callback resumes and final ordinary
   suffixes. Show the actual stop occurs within the interpreter
   fuel. search_pair gives k + L.steps ≤ final.steps, not an
   upper bound on final.steps. Account for all rounds by
   accumulating ledger increments and charging visited records,
   partner scans and bucket inserts to their distinct slots,
   plus the actual number of offers. Do not restart the numerical
   allowance at each resume. At the root cut in §1 the initial
   descent is already inside the traversal cost.
4. Retain reports on the actual physical and model paths. In
   reports_of_returns the membership inclusion for the common
   list is reflexive. On success compare the selected cells
   at the same chosen coordinate and use same_target for the
   following layer. On failure retain the empty-trace zero
   suffix and still prove Clean. Record.run charges only the
   base execution. The chosen replay uses the recorded map.
   Matching only the returned Boolean misses this obligation.
5. For TargetStages.Reached, HT2 gives top unconditionally,
   HT1 gives middle after the first success, HT0 gives bottom
   after the first two. After all three the owner still needs
   its own model-side permitted reads and physical comparison.
   The lower heap has no owner phase. The stopped paid execution
   must separately produce the capped visits, history and boot
   link, using j < 15 and i + 2^21·j < 2^25 with absolute i.
   Neither the cap nor the common key-loss event comes from
   lower search determinism.

This is a paper decomposition. In particular it distinguishes the
root installation, which uses the existing installation witness,
from the strengthened phase frames, callback comparison, fuel
accounting and startup/visit realization still needed in Lean.
