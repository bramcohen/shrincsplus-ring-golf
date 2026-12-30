# R3o. A finite first owner return on an installed row

This is a paper proof for the normalized witness of ReaderFirstPass §1.
The actual reached-row application has different loaded words. Keep that
parameter in the tree comparison. See SignLogOwnerModel, SignLogOwnerPorts,
SignLogCapChildNormalized and SignLogOwnerFirstPass (all at 2752).
The machine interface here is the one on w2-a5-integrate with
Installed.normalizedPrepared from w8-child-insert-b.

## 1. Which witness

An arbitrary OwnerRow cannot work. Take constant Unit fields and exitOne
constantly false. No lemma about machine execution implies that predicate.
Use layoutDeep and the normalized row of WorkerThreeRebase §4. Store
(p,c) in T with c the upper carry at p, default zero if unavailable.
Store p and the normalized leaf table in N (a dependent sum). Use false
on mismatched p. On matching inputs exitOne means a finite first successful
tree return in the isolated run below, before the writer. A failure return
or log cut counts as failure. No totality assumption is needed.

Here are the exact R1 interfaces needed, stated with local abbreviations.
Write J p for L.leaf.J p, and norm p y for the table component of nb.
For every p x require a fixed permutation rho of J p and the readback

    ∀ v : J p → Ans, norm p ((L.leaf.place p).install x v) = v ∘ rho

where rho sends normalized coordinates to physical coordinates. This is
the quarter input swap, with identity elsewhere, determined by the fixed
deep inputs. Equivalently absorb rho into the placement. The proof only
uses this formula on menu, tree and judge packets. Use t_hi for the carry
and nb_F for the normalized table, since the row itself and deep packets
are in F p. The R1 correspondence to the reached signer is separate.
Do not identify J with LogRows.R by definitional equality. Send an Atom
or a draw to its underlying D coordinate and its leaf classification,
then through rho. Injectivity follows by forgetting subtype proofs and
using packet injectivity. The two images are disjoint by the low byte.
Thus split by drawSplit of this draw embedding and embed atoms into its
nondraw complement. This works also if J contains extra coordinates.
For y the installation, f the normalized read function, z the first
component of sp.equiv v and e this Atom embedding, the exact laws are

    ∀ a : Atom, f (a.query p) = z (e a)
    ∀ j : Index, response p f j = BitVec.ofFin ((sp.equiv v).2 j)

These are placement freshness and draw_read. In particular Index is
already Fin (2^256). Use payload, the same equivalence as pack.

## 2. A total start

Fix an initial sign input. Override only the HT0 count cells of its
initial machine to make boot. At ptr k j store count k j for k ≤ 11,
j ≤ 435. The stride 8192 exceeds 8·435 and the aligned addresses lie
in [0x28200,0x40000). Each count is bounded by the number 54^k of
digit strings, by forgetting the sum, and 54^11 < 2^64. Thus
HalfDecode.Table boot holds. Keep initial zeros in the choice bank
[0x800000,0x800000+24·1134), which is outside input and ROM.
Take mark constantly zero and a the first projection of
Digest.layout.symm (⟨p,choice⟩,0), with all choice indices zero
(rawMass is 745, 820 or 828). Then pick mark a = some p by the inverse
law. Take sa zero. Write start = ownerStart boot sa a p c.val.
This is a synthetic cut. No digest query or row visit has to produce it.

Repeat OwnerStartup.primed directly. Use owner_parameters and
PathData.loaded.transfer on unchanged ROM above 0xff6000,
startup_buffers on [0x70678,0x710e0), and salt_start on the unchanged
zero word 0x70010. This gives Primed at start.setPC 0x69cc.
legal_owner gives Legal there. Its limit at 45 is 35, so use
RingDigits.decoder45 on the preserved FieldConstants for the additional
bound of 13, as in paidTraced. Seeded holds with the entry itself. Extend f by zero away from
the normalized row, including seed and deep ring calls. Deep rows 2..45
have row none, and seed packets are outside the leaf. This extension
implements zero base without modifying the seek state after execution.
Each output triple of row two is the unpacking of a zero answer,
including the last unary call, hence zero. The same argument works
inductively from the seed if a child is forwarded. No restriction on
the quarter, half, tip, merge or judge answers is imposed.

Use clearTraced on identical inputs (reflexive SameInputs, same guard)
and seekQuiet on the resulting clear cut. Keep the path, the copy frame
and the fresh counters together. The RangeResult.copy proof in
clearTraced gives the guard and sibling bounds, hence RingFields via
CopyBounds.fields, transported by KeptCopy. The high frames through
pay/decode/install, rows, clear and dispatch preserve the choice bank,
so emptyChoices.bound gives Choices by specializing to 21 by 54.
They preserve the pair ROM as well. For Installation retain the same
dispatch tree and initial debit as in installedSearch. Alternatively
compare the two paths up to the seek by determinism at the ends of the
same metadata, 44 row blocks, copy, flag clear and dispatch, before
existentially hiding the cuts. Use the cost calculation of normPrefix
(owner_jump, price_bound, normReserve). This gives one t with all the
arguments of normalizedPrepared other than model, good and ok. In
particular one must retain the copy facts during this construction.
The existential result of normalizedOwner alone omits these facts.

## 3. Physical tree comparison on Good

Let d = height p, w = d.count and load be the pairs of row-two words at
the quarter sites, encoded in Endpoint (zero above, arbitrary valid
fixed loads for a reached application). Set

    M := OwnerModel.model w ((number hw load).trans e)
    r := M.rootOf z
    old i := if i < 4 then 9667 else if i < 8 then 2319
             else if i < 16 then 1183 else (childLayout d).cap i

The comparison target, for pos : Position t supplied by normPosition, is

    r.Good 0 → ∃ tips : TipUnique d f t,
      let A : Data d f t := ⟨pos,tips,old⟩
      A.root.rawPhys f = M.rawPhys z

Use the packet readbacks above and the actual position, loads and ROM
at t. Relative to the physical heap index i with 2^k leaves below it,
the first owner is i·2^k − w. A nonleaf uses merge (k−1) at index
i − w/2^k, and the children double that index and add 0 or 1.
At i = w+o use tip o. There are no root merge calls in this comparison.

Good forces rawPhys to be some (L,R), since none gives empty draws.
Invert successful joins and steps recursively. Record at each node the
actual list in order, its Nodup, and the bounds oldCap ≤ length ≤ newCap.
At all menu stages the two bounds coincide. For a zero-bit join the
pair at j²+k with k<j is (j,k), and at j²+j+k with k≤j is (k,j).
Indeed newp at 2j appends j entries and at 2j+1 appends j+1.
The inverse on x,y is x²+y for x>y and y²+y+x otherwise. Check the
ROM by the following finite equality on SignImage2752.payload, with
P the preceding pair function.

    ∀ i : Fin 616, ∀ b : Fin 2,
      ((Signer.payload.drop (84*256))[2*i.val+b.val]?.map BitVec.toNat) =
        some (if b.val = 0 then (P i.val).1 else (P i.val).2)

This equality was also checked directly on all 1232 committed bytes.
For Lean use the block skip of SignMenuRun and split the finite check
into blocks. The half counts 25,17,15 are ≤ 5² and 616,274,211 are
≤ their respective squares. Thus every selected index is in range.

For each quarter site 4o+2b+e the five leaves use serial o b e,
pairTag nonce 0..4 and load at that site. Each subsequent unary level
uses the same base with offsets 256·n for n = 6 down to 0 and second
input zero. Reassemble unpack as lo + 2^64 mid + 2^128 hi, giving
the low 121 bits plus 2^121 times the 64-bit limb at bit 128 modulo
131. This equals the endpoint decoder. Induction on walk proves
equality of its first projection at every index, regardless of the
capture digit, which affects only the second projection. Apply the
same induction at half site 2o+b with parent o b, nonce zero and the
quarter pair P(k). The serial bases include the degree offset of one.
In both cases packet words 3..7 place y at bit 254 and x at bit 383,
so the Atom readback applies with this operand order.

The final half lists are Nodup. Equal physical halves at two tip
requests therefore force equal left and right selected indices by
get injectivity on each half list. Apply the inverse of P and then
tipUnique_iff. This avoids unconditional TipUnique, which fails for
the all-zero menu. With these tips form A. Its leaf list at i = w+o
uses exactly the pairs just identified, in order, and the same
tipWords. The output decoder now keeps 120 low bits and scales the
residue by 2^120. Widening and projecting back is identity on this
image. Thus A's singleTip accepts the same full duplicate-free list.
Induct upward. The two child lists agree, so stopStep, low-bit
filter, disc and take agree. The merge reads the same joinWords
(position and merge height/index above, two label words per child).
The old threshold is Data.old, using the cap at all unchanged nodes.
Nodup and the threshold test therefore pass with the same list.
This proves equality for both full root children. Apply rootFromRaw
for order and Good and ovfFromRaw for overflow, before discarding
any unused suffix for the latter.

## 4. The right exceptional event and price

The exact strengthening of model_events needed here is

    theorem model_short {Q : Type} [Fintype Q] [DecidableEq Q]
        {w : ℕ} (hw : w = 16 ∨ w = 32 ∨ w = 64) (e : Ports w ↪ Q) :
        pr (fun z => ¬ ((model w e).rootOf z).Good 0 ∨
          (((model w e).rootOf z).Good 0 ∧ (model w e).ovfOf z)) ≤
            (Uniform2753.CountScreen.Rates.loss 0 : ℝ)

Take this event as short. Do not add failure to reach 1150000.
CapEvents.old alone loses too much precision. Keep the same slot
construction as RootModel.capEvents_owner up to the call of
owner_coupled_capEvents. On the combined slot set T the three counts
are 63876, 70244 and 89220. Thus #allRepPairs ≤ T² ≤ 89220² < 2^33.
Use slot_repeatsCap with k=33. RepeatsCap.bound costs 2^(-86).
Apply pr_coupled_le to cov_old, then pr_or and hold.bound with
loss 722181 (profile w) ≤ bill w ≤ 39 / 2^36 as in the old proof.
Keep CapEvents.bucket unchanged. Another pr_or gives the bound

    39 / 2^36 + 1 / 2^86 + 1 / 2^111 ≤ 39 / 2^36 + 1 / 2^80.

Apply pr_equiv sp.equiv and pr_fst as in Orders.fromOrders. This
accounts for the entire loss under uniform replacement, with no
conditioning on an earlier visit or on the physical tip embedding.

## 5. Progress and issue

Use the following interface at the same v, f, z and start as above.

    (M.rootOf z).Good 0 → ¬ M.ovfOf z →
      LogCap.OwnerPass.Prepared f c (response p f) ((M.rootOf z).order 0) start

Indeed §3 transfers both premises and the order to A. Apply
normalizedPrepared with the witnesses of §2. In particular this proof
does not use targetOwner's Reached or OwnerReturn hypotheses. In the
reached variant use the actual boot, seek and loaded words and apply
the same comparison before passing Prepared to OwnerAt.

For clarity the purely logical adapter has this Lean statement, with
the namespaces of Orders.fromOrders and Mask.OwnerFacts open.

    def ownerOfOrders {D : Finset Query} {L : Layout D}
        (U : OwnerRow L) (p : P) (x : D → Ans) (sp : DrawSplit (L.leaf.J p))
        (c : Fin (newCT 0)) (root : (sp.N → Ans) → Root)
        (ovf : (sp.N → Ans) → Prop)
        (small : pr (fun z => ¬ (root z).Good 0 ∨ ((root z).Good 0 ∧ ovf z)) ≤
          (Uniform2753.CountScreen.Rates.loss 0 : ℝ))
        (run : ∀ v : L.leaf.J p → Ans, let z := (sp.equiv v).1
          (root z).Good 0 → ¬ ovf z →
          lost (strictHit c) (matchOffer c) (fun j => BitVec.ofFin ((sp.equiv v).2 j))
            ((root z).order 0) 14 = false →
          U.exitOne (U.t p x) (U.nb p ((L.leaf.place p).install x v))) :
        OwnerFacts U p x

Set carry to c and pairs to DirectRows.listSeries of the first
722181 elements of r.order 0. Root.size gives length and Root.unique
gives Nodup by sublist. For issue negate short to get Good and no
overflow. DirectRows.refusal identifies exhaustion with lost on that
prefix. If lost were true on the full list, failed_take would give
true on the prefix too. Thus it is false. Use §1 for the tape.

Unpack Prepared as l,I,s,n,b,order,init,pre,zero,size,room. The last
false equality is Wins by zero. Ordered.run gives a prefix to t' with
Typed t' in at most b + 12265·(r.order 0).length steps. Concatenate
pre. Typed contains OwnerCodec.Returned, in particular pc = resume l'
and x10 = 1. The total is finite even with the extra 84845 removed.
There is no need to execute the writer to witness exitOne.

Here is the first-exit detail. Use the local return cuts of owner_cut
(handler, zero, refused) and the successful resume with x10 = 1.
Choose the least cut along the prefix just constructed, including its
endpoint. If this were a failure, owner_cut forces a deterministic
continuation to 0x8ce8. In the zero case the branch jumps to the
handler. In the refused case refusal_return first restores the caller
with zero, then takes that branch. No intermediate instruction of the
restore sequence is a successful resume (the only resume reached has
zero). Hence the successful endpoint cannot be in this continuation.
It cannot follow it either, since Prefix forbids crossing ownerStop.
The handler itself has a different pc. This proves first success even
though ownerStop alone is not the tree return predicate. Equivalently
one may retain Done.selected_iff and Resume in the proof of Ordered.run
to see each losing callback resume on the suffix and the first winning
one return one. The initial slot counter is 1150000 as in FreshCounters,
not the historical 722181. The latter is only the priced prefix and
success uses at most that many draws.

The first transcription is ReaderOwnerIssue2752. RootModel.owner_short
accepts the slot count and two old profile witnesses from the owner kit.
ownerOfOrders packages the loss and successful full order implication
as OwnerFacts. The machine comparison and concrete R1 fields remain
separate from this adapter.

### Eliminating earlier exits in Lean

Write Hit h s i for existence of a Prefix from s of length i to a
resume pc with x10 = 1. Use the following stronger return witness.

    def FirstOne (h : Hash) (s : MachineState) : Prop :=
      ∃ i, Hit h s i ∧ ∀ j, j < i →
        ¬ Hit h s j ∧ ∀ t k, Prefix image h ownerStop s t j → ¬ RetryCut t .owner k

    theorem firstOne_of_prepared {ι : Type} {h : Hash} {s : MachineState}
        {c : Fin (newCT 0)} {f : ι → Ans} {xs : List ι}
        (ready : Prepared h c f xs s)
        (win : lost (strictHit c) (matchOffer c) f xs 14 = false) : FirstOne h s

Take the least hit up to the typed endpoint. To avoid enumerating
intermediate instructions in the refusal path, use Typed.end_at as a
determinism certificate. At CYCLE_LIMIT the final pc is 0x74bc. Any
earlier retry cut has k ≤ 54 by its constructors. owner_cut would
finish in k−45 ≤ 9 further steps, within the 84845 slack, and
Prefix.finish would give pc 0x8ce8 at the same limit, a contradiction.
Thus there is no earlier retry of any of the three forms. The hit
witness is still the pre-writer return, independent of the later pc.

ReaderOwnerPrepared2752 specializes the probability result to the
owner kit and proves FirstOne. Isolated.row stores the normalized
table extended to Hash. Isolated.facts accepts the Prepared premise
at the installed normalized hash, with the answer function already
rewritten by draw_read. It does not require reachability or a writer
success premise.

### Realizing the synthetic boot by an existing count routine

Instead of constructing the HT0 cells individually, one can also
allow the unused HT3 cells and padding to be written. In Lean take

    structure FixedBoot (input : ShrincsGolf.Input legacy2752.sizes .sign)
        (v : MachineState) : Prop where
      table : Signer.HalfDecode.Table v
      frame : ∀ q : Word, 0x40000 ≤ q.toNat →
        v.getMem q = (initialState legacy2752 .sign input).getMem q

    theorem fixedBoot (input : ShrincsGolf.Input legacy2752.sizes .sign) :
        ∃ v, FixedBoot input v

Run Signer.Counts.run at the initial state with pc changed to 4332.
The entire workspace [0x10000,0x40000) is initially zero by
initialState_sign_getMem_zero. Done.ht0 gives the table by
HalfDecode.from_counts and Done.frame gives frame directly. None of
the preceding priming or legality arguments use the registers of boot
or its low memory. In particular there is no need for a successful
prior HT3 search. The independent argument for the dummy digest is

    theorem dummyPick (p : Place) :
        ∃ a, Uniform2752.Digest.pick (fun _ => 0) a = some p

with the inverse packet specified in §2.

ReaderOwnerBoot2752 supplies fixedBoot, dummyPick and FixedBoot.primed
(including Legal and emptyChoices at the initial jump). These inputs
are independent of the visits of the signer.

### Retaining one installed cut

In the proof of seekQuiet replace dispatch by dispatchInstalled.
Keep its extra witness w, the entry pc, steps, Ready, stack and
position, deriving the entry link by ready.link.symm.trans seek.ready.link.
This is precisely Installation from SignLogCapOwnerStart2752. Retain
installed start out and extraInstalled start out at the same time.
The result used here has the following type, where InstalledCut is
definitionally Installation, with the same fields in the same order.

    ∃ t, Charge h u t 0 28099 ∧ SearchStart d s t ∧ KeptCopy u t ∧
      ExtraFrame u t ∧ InstalledCut d t

Take the left output of clearTraced. Transport fields by
kept.inputs.triple and the empty bank and ROM by composition of
the two ExtraFrames above 0x800000. The charge from clearTraced
is at most 807293+32853187. Add 28099 and the single jump to get
33688580. This retains every witness at the very same seek and
does not require equality between existentially chosen states.

ReaderOwnerSeek2752 uses the child branch's dispatchInstalled
verbatim and supplies FixedBoot.seek. InstalledCut unfolds to the
type of Installation there. The copy, bank and ROM conclusions refer
to the same t as the prefix of length at most 33688580.

### Installing on layoutDeep

Put J D p = (layoutDeep D).leaf.J p. For each p let rho be an
equivalence of J D p depending on the old table x only through

    ∀ d ∈ (layoutDeep D).leaf.F p,
      (∀ j, (layoutDeep D).leaf.block p j ≠ d) → x d = y d

This is the interface for the R1 exterior permutation. On an arbitrary
query q read zero outside D or outside the leaf fibre. On that fibre
use x at block p (rho p x j) for j the proof-carrying coordinate
of q. This is determined on F by the displayed condition and own.
After installation of v the displayed condition holds by install_off.
The read becomes v (rho p x j) by placement freshness.

Use the inclusion of R D 0 p into J D p followed by rho p x, called inc.
Define draw = hdr.draw.trans inc. Lift the embedding Atom.cell by
mapping a complement point j to inc j with its nonmembership proof
obtained by cancelling inc. This proves both required laws in §1 with
no surjectivity condition on the inclusion. The exact target statement
for the composition uses A the resulting Isolated instance, h the
header, one the one-block domain assumption and e the lifted atom map.

    (ready : ∀ v : J D p → Ans,
      let z := ((drawSplit draw).equiv v).1
      let f := A.norm p (((layoutDeep D).leaf.place p).install x v)
      let M := model w ((number hw load).trans e)
      (∀ a : Atom, f (a.query p) = z (e a)) →
      (M.rootOf z).Good 0 → ¬ M.ovfOf z →
      Prepared f (A.carry p x) (response p f)
        ((M.rootOf z).order 0) (A.start p (A.carry p x))) :
    OwnerFacts A.row p x

Supply the atom law to ready, rewrite response by the draw law and
apply Isolated.facts. All choices of coordinates precede v.

ReaderOwnerLayout2752 implements this composition as Basis.facts.
Basis.exterior and Basis.high concern only the permutation and carry.
The remaining ready premise supplies machine execution on a good
nonoverflowing tree, given the proved packet readbacks.

### Exact pair-table readback

Use Wire.tickets and Wire.rootTickets directly to express P in Lean.
Write byte s j for (s.getByte (MenuMiss.w (0xffb400+j))).toNat.

    def Reads {n : ℕ} (s : MachineState) (j : ℕ) (pair : Fin n × Fin n) :=
      byte s (2*j) = pair.1.val ∧ byte s (2*j+1) = pair.2.val

    theorem root_read (high : High (initialState legacy2752 .sign input) t)
        (w : Width) (j : Fin (rootCount w)) : Reads t j.val (rootTickets w j)
    theorem half_read (high : High (initialState legacy2752 .sign input) t)
        (w : Width) (j : Fin (halves w)) : Reads t j.val (tickets w j)

Drop 84 ROM blocks by the skip lemma of SignMenuRun. Check the
prefix of 2·rootCount bytes against flattening the corresponding
rootQueue prefix, each pair contributing the list of its two values.
Check the first 50 against queue in the same way. These are four
closed list equalities. For any pair list, induction on its index
shows that flattening moves the two entries to 2j and 2j+1, since
the cons case prepends exactly two elements. Read the same bytes
in initialState by initialState_sign_getByte_data, then use High at
the aligned words. Thus the computation is linear in the table size
rather than repeatedly indexing the whole image.

ReaderOwnerTickets2752 states these results as Menu.Rom.root_read
and Menu.Rom.half_read, using the two ticket lists directly.

### Exposing the adaptive tip witnesses

For the proof in §3 use the following lemma. Here h = halves w,
n = rootCount w and the embedding e has source TipPorts.

    ((tip h n).build e).tree.evalPhys z = some xs →
      ∃ l r : Fin h → Endpoint,
        ((half h).build (lhs (lhs e))).tree.evalPhys z = some (List.ofFn l) ∧
        ((half h).build (rhs (lhs e))).tree.evalPhys z = some (List.ofFn r) ∧
        Function.Injective l ∧ Function.Injective r ∧
        Function.Injective (fun j : Fin n =>
          (l (rootTickets w j).1, r (rootTickets w j).2)) ∧
        xs = (((rootQueue w).take n).map fun ij =>
          labelDec (z (rhs e (l ij.1,r ij.2))))

Invert the outer Option.map from recode and then the evalPhys match
at the zero-bit join. For the children use phys_spec, with oldCap
and newCap both equal to h by Fits. Express each list by get with
a cast of its index bound. List.nodup_ofFn gives injectivity.
Consequently stopStep is 2h. Use List.ofFn_eq_map and Wire.discovered
to pull both child maps through disc, then commute take and map.
The decoder composition is shrink_widen. Equality of two selected
pairs cancels l and r, then rootTickets. This proof applies for any
fixed e, including those obtained by composing number with the
normalized atom embedding. It does not postulate independent replies
at adaptively chosen sites.
