# Which equalities a physical lookup actually consumes

Rows 4.5.4 and 4.5.6. This is a paper refinement of
[ReaderInstalledProducer §§16–43](ReaderInstalledProducer2752.md).
Use the lookup, receipt and Visit definitions at 113930c70
and the defaulted scan of 16bdc0301.

## 1. A fixed function of exposed data

Let o be the approved observation at a member, before supplying
any independent fill, key column, suffix or actual invocation.
It includes the public pair, active places and the **projected**
higher and selected owner records permitted by
[DeepRead §5.1](Uniform2754WorkerThreeDeepRead.md).
Supply a function read of o, the place and the ticket. A ticket is
the salt and the digest word. Test the digest route by pick at the
pair and the place by active. Extend the primitive sends by this
ticket when reading its fields, even if the ticket is never issued.
Use absence at failed guards or a missing required field. Construct
every entry this way, including those on unsupported histories.
This describes an ordinary finite table by tabulation. There is
no existential search through successful runs.

Use the following less restrictive alternative to Pieces when
several records correspond to one observed key. Let the records
at (o,p,q) be a finite **exposed** list. Run the field projection
on each. Use the first present vector only when every present
projection agrees with it, otherwise return none. If the supplier
has canonical selected ancestry, this list has one entry. Compare
vectors after converting sibling pairs to their numeric values,
decoding the four special quotients, and projecting the selected
cuts. No equality is required at an unselected bank address.

~~~lean
def unanimous {V : Type} [DecidableEq V] (xs : List V) : Option V :=
  match xs with
  | [] => none
  | v :: vs => if ∀ w ∈ vs, w = v then some v else none

theorem unanimous_hit {V : Type} [DecidableEq V] {xs : List V} {v : V}
    (present : v ∈ xs) (agree : ∀ w ∈ xs, w = v) :
    unanimous xs = some v
~~~

The empty list contradicts present. On a cons, agree at the head
equates it to v and agree on the tail passes the test. For use
with Values take classical equality or a finite vector indexed
by the actual saved-slot subtype. The test is safe only on
permitted data. In particular *adding* a candidate visible only
to another trial could change presence. The preferred construction
uses the one chosen ancestry. A list from all physical completions
is inadmissible.

## 2. Exact numeric obligation

In the Routed namespace of ReaderInstalledRoute2752 take
x : Paid and r : Retained x d w z s i. Define the following
proposition using its existing variables and names.

~~~lean
def NumericAt (r : Retained x d w z s i) (v : Values) : Prop :=
  Aligned r v ∧
    ∀ j hj, v.saved j hj = (Signer.PackValue.triple s.mem j).toNat

theorem numeric_sources (r : Retained x d w z s i) (v : Values)
    (out : ReturnedOffer x s i) (ok : NumericAt r v) :
    (v.row x.roots x.p).Sources (ticket x) (profileIndex r.a) r.reads r.o ∧
      SavedLink (v.row x.roots x.p) x.h s
~~~

The first component is sources r ok.1. For the second apply the
reverse implication of out.savedIff with profile equality rfl
and ok.2. This uses the full physical callback trace. It takes
no availability information from LowRun.

To prove OutputRows fix the produced signature, its kept place,
arrival, halt and output-buffer equality, exactly as in
[ReaderInstalledOutput2752](../../src/ReaderInstalledOutput2752.lean).
Use loggedPaidHit once on this invocation, obtaining the actual
paid record, ticket identity, ReturnedOffer, LoggedAt, arrival
at the selected end and arrival at the final state. Take
out.keptHead, preserving the witness r and its Front, Launch and
Held. It suffices at that witness to exhibit v with

    get x.p (ticket x) = some v ∧ NumericAt r v.

Use the common successful boot scan to rewrite the pair as
x.roots by Option.some injectivity. Rewrite the issued key to
ticket x, then use routed with the kept proof. Supply the same
receipt witnesses, x.rootWords, both arrivals and the halt to
Visit. Its last two fields are exactly numeric_sources. This
is the construction in outputOfCatalog after removing the
intermediate Parts and Pieces projections. It does not demand
that every Retained arising from arbitrary other payments has
a projected record. One may keep the original stronger route
where available.

For two issued trials with identical o,p,q the read function has
the same result by substitution. Once each single-trial supplier
proves numeric correctness, injectivity of some gives the same
numeric vector at both visits. Conversely identical outputs on
successful trials alone give no proof that read is available or
even defined from o. That direction would be circular here.

## 3. Projection and comparison plan for the remaining fields

These are targets for the physical provider. Each assertion about
actual stored data still needs the indicated link to the machine.

* Use the selected heap ancestry at the active place from the
  support construction of ReaderPhysicalSupport2752 at 83b7932f8.
  Use both present quarter ranks linked by the completed half,
  including a previously cached quarter. Read the opposite half
  and opposite quarter marks at the two digest turns. Compare the
  record via the completed half and quarter pointers at tipAt r.
  Never select an absent rank by its padded value.
* Follow the winning callback at the same place. The retained
  ordered offer request selects its recorded answer. Take digit j
  of that answer, then the owner column at 53 minus that digit.
  Read the projected record at this cut. The address equality
  required for the machine is 0x800000 + 24(54j + cut), for
  0 ≤ j < 21. Only this one cut per column is consumed. On the
  same selected quarter read its nonce, comparing the 32-bit
  load at the quarter address plus 48. Equality of the pointer
  is needed before identifying the nonce.
* For each layer use the selected tip nonce and opposite tip on
  the recorded path. Compare the nonce with nonces r.pr and the
  tip after HT3.value and division by newCT. Recover the ordinary
  path by predecrementing the cursor from 180 in traversal order.
  The counts (7−b), 8, (9−a), 8, (4+a+b) sum to 36 for the two
  profile bits, and the terminal cursor is 144. Thus entry j,
  indexed in increasing output order, is traversal entry 35−j.
  The machine comparison must use siblingAt at x.rowIndex and the
  actual observed profile. Comparing only unordered sets or using
  the forward traversal index would fail already on two unequal
  siblings. In SignPathModuli.lean, dst_eq and slot_inverse put
  traversal step 35−i.val at address 0x70000 + 24·(144+i.val)
  for each i : Fin 36. This agrees with path_position in
  SignLogReaderFields2752.lean. The layout theorem in
  SignPathModuli.lean fixes entry 144+i.val of Wire.layout k to
  (104, Verifier.pathRadix (Wire.pathMod k i)) for every k : Fin 4.
  For this profile and output slot set m = Wire.pathMod k i.
  First identify the raw opposite sibling as HT3.value x y.
  Under 0 < m ≤ 512 and HT3.value x y < 131·2^120, encoded_eq
  in SignPathEncoding.lean then identifies the stored words as
  low and high of Verifier.pathQuotient m (HT3.value x y).
  This comparison still requires the value bounds and padding
  conditions. It covers slots 144 through 179 separately from
  the four special quotients.
* The upper records give the screened answers for the three
  returned callbacks. At layer l compare to the first state of
  r.pr at Attached.lower l. The sufficient witness is Completed
  with Back status one. The chosen index is width−1−digit in
  column order. Read HT0 at stride 43, HT1 at stride 54 and HT2
  via Reveal.Top.offset with the actual top index. These are
  the three cases of placed. The short first top column uses
  width 42. AlignedUpper.read and KeptHead.fixedMark give the
  numeric saved entries beginning at 69, 91 and 112. To compare
  two launches it therefore suffices to preserve the selected
  digit and the encoded record at that digit's cut. Full equality
  of all discarded screened words would be a stronger goal.
* Low marks use Genuine, LoggedAt and the forward descent of
  ReaderInstalledProducer §§19–36. The selected upper, owner,
  deep and sibling records have to use the same retained receipt.
  Existence of an unrelated successful payment is insufficient.

For grants use the ticket irrespective of pack success. At equal
public histories the prior tickets agree by the earlier public
prefix induction. Their union of primitive sends and its finite
closure are identical if those sends depend only on the common
ticket, public route and chosen index skeleton. Hide the values
of ungranted marks. Any previously issued payload that read the
varied coordinate would already have granted it, contradicting
its present hidden status by monotonicity. Hence the two previous
payloads agree by evaluating the same field rule on the same
visible values. Cached replies then agree by the first issuance
or read that produced them. This argument requires the grant
index skeleton, including the active branch and availability of
each stored path, to stay fixed under the allowed move. A
missing-entry test depending on an ungranted word would break it.

## 4. Routing and the optional scan

Install the chosen ticket table **before** calling scanRows.
For t update only (rows t).signing.rows. Use the final pair
(memberScan t).getD (0,0) and the final cache activity computed
by poolInput on the scanInput row. There is no recursive demand
for the updated ticket table in these projections at 16bdc0301.
memberScan uses raw and ordinaryHash. scanInput updates pair,
keep and fixed. ordinaryVector uses the seed and ordinaryHash.
MenuSource.build replaces the selected input fields and keeps
signing. The cache, the seed and the pair therefore agree
pointwise before and after the table update. The revised
eligibility in ReaderPoolLaw must also be chosen before this
update using only source decisions.

Instantiate scanOfMembers on the updated rows, and instantiate
the menu supplier on **these** rows with the projected premises.
This obtains MenuRows for the actual base, snapshot and trial
without transporting a theorem between two different draws.
Indeed the lookup can change the suffix path and the destination
table, so pointwise equality of the resulting snapshots is not
justified by equality of cache fields alone. With TraceReady
replaced by the restricted control supplier, the same argument
requires the pre-install E predicate to ignore signing.rows.
Check this field when that supplier is instantiated.

In ofCatalog keep scanAt as the defaulted pair equation through
runMatch. On the chosen active signing prefix apply activeTop act
sign scan. In the none case an issued sign contradicts the boot
miss path. In the some case the equality is the required pair
identity. Pass this successful equation to orderWitness's order
supplier, topAgreement and the output proof in §2. This avoids
assuming success on a usable row where no sign is issued.

## 5. Remaining two-trial checks and the row interface

Here are the proof searches that the supplier comparisons require.
They are approaches, with the following premises still open.

1. For an active representative take the selected Shot from
   OnSupport at the ordinary place, with E holding for that record.
   On the actual hash force the chosen place at the first banked
   payment by firstPaidAt. Compare the recorded upper result with
   that forced payment. The E witness must carry a successful
   upper prefix compatible with this ordinary record. In particular
   it must certify availability of its successful calls, not just
   an implication conditioned on a second success. Otherwise the
   argument cannot start. Compare builders, then transfer each
   successful search to obtain the same terminal owner carry.
   Compare the two owner runs up to the first different demand.
   At a common cold demand the successful left run supplies a
   present rank. Its reply is prescribed at the physical address
   for this place, hence the right run has the required projection
   even before its success is known. For warm demands use the
   earlier paired miss. Continue through retries, then use the
   common selected status. This is the one-sided version of the
   intersection argument. Agreement restricted to two successful
   traces cannot establish the existence of the second success.
2. For equal secrets and different messages compare the two
   Returned.trace prefixes with their own treeState starts.
   At the common leaf index k = HT3.sibling p.2.2.2.val 0 use
   HT3.sibling_bounds and the two SavedPath.Data.saved equations
   to reduce label equality to the two low/high source words of
   SaveTop.source. This is the proof of savedLabel with distinct
   trees and an explicit equality of their source words. Prove
   the latter by comparing the leaf arrays from beforeTip and
   the selected scan path. The secret buffer agrees, common
   trace packets avoid tag 3, and the scan must preserve the
   compared slots. It is insufficient to equate chosenPair alone.
   For different keys one needs common triples from the exposed
   upper supplier instead of secret-buffer equality.
3. heapAllowed in SignLogA5Packets2752 gives permitted, hence
   avoidance of tag 3 for the same-key comparison. For different
   keys this fact alone does not imply equality. Use a finer
   invariant on **finish** requests, tracing each offer back to
   its one-block header with low byte 4. Apply DirectGate.offer
   and DirectGate.read on both sides with Fixed, Attached, Keeps,
   common ordinary reply and domain inclusion. Separate build
   requests, where the supplier compares stored triples instead.
   Do not assume heapAllowed implies the offer header condition.
4. For the row test, project Ut₀, Us₀, Ub₀ and Uo₀ at the same
   Calls value. Expand the nested Step.prev in suffix and branch.
   The two tree indices are s₁ + 512s₂ and
   b₁ + 1024(b₂ + 512b₃). Compute the owner carry by mapping
   outCarry over rec0 and taking the default zero on none.
   Project nb through nb_install. This handles the row definitions
   in Uniform2752ReaderRowsLog. Matching the actual normalized
   owner entry, retry and every common request to that Calls
   value still uses the R1 and R3 suppliers.

## 6. Common member, label projection and physical order

Rows 4.2.3.2, 4.2.3.2.1, 4.5.1.1.2, 4.5.1.3.1, 4.5.1.3.1.1,
4.5.1.3.2, 4.5.1.3.2.1 and 4.5.3.1.1
use paper proposals genuineAt and orderOfFirstTransfer below. The
cut comparison requires the section 2 suffix, both eligible cuts
and common carry and cache. eligibleCut is a paper interface in
NonceTopAudit2752 at 745f07621. ReaderPhysicalSupport2752,
ReaderPhysicalFitted2752 and ReaderPhysicalEligible2752 are notes
on bramcohen/astra-w19-supplier at b34d1ad8e1. For Lean sources
use bramcohen/astra-w22-nonce at 9882a9262b throughout this step.
ReaderPhysicalSuccess2752 lines 44 and 97 give HasOffer and FirstTrial,
ReaderPhysicalTrial2752 lines 27 and 32 give Shot.success and shot_iff
(with the place equality), and ReaderPhysicalHit2752 line 15 gives
sameOwnerEnd. The offer implication in the displayed transfer
remains a premise.

Use the definitions at 3d8d25f60 and the one-sided support
selector in ReaderPhysicalSupport2752 on bramcohen/astra-w19-supplier
at 231be21b3. In the namespace Installed.SignedRow use the
variables of ReaderInstalledCompiled2752 and opens of
ReaderInstalledGenuine2752 and ReaderInstalledRoot2752.

~~~lean
theorem genuineAt (hb : Bank.book ⊆ D) :
    let B := installedDraw rows Q sites back
    let u := indexAt rows Q sites back ω
    Genuine (extend D ∅ (B.lastTable ω.val i j)) (key i j)
      (U (rows u).seed (extend D ∅ u.val.2.2.1))
~~~

Write P for plan (compiled rows Q) sites, t for (P.link (Q−6)).symm ω,
u for t.1. Under the eligibility transport of ReaderPoolLaw §4
take t **after** applying that transport. The inverse is applied
to ω alone. Projecting t.1 gives the same member for every pair
of columns. In particular the ordinary H = extend D ∅ u.val.2.2.1
and S = (rows u).seed are common. For every deep cell c the query
is in D by hb (Bank.included rfl), since deepQuery has block
index zero. Apply attachedExpanded (prepare (compiled rows Q))
at ω,i,j. Its menu is the compiled signing menu at H, its seed
is S by reduction, and its background argument is H. Apply
lastKeeps B ω i j, then genuine at these three proofs. This is
the statement displayed above. At an exposed location l the
same attachment's quarter equation identifies the gate's Q.Z l
with U S H l by definition of the quarter construction. For the
stronger comparison to the sampled physical table, use seed_congr
on readSeed and labels_eq in reverse on readDeep, exactly as
in actualZeros of Uniform2752NonceSupplierBlocks at e10bcd73c.
This gives function equality before projection to the two zeros.
No scan success or owner success is a hypothesis of genuineAt.

The common tree is treeAt a Q (coinAt T a D R u.val)
(packetKey H (rows u).signing.pair). Labels have domain Empty ×
Coord. The opening and payload in Signing.menu use the same
signing record, salt, active function and digest table at H.
The active lookup is the same selection at each place from the
ordinary vector, since it is computed on u before a key is supplied.
For two histories supplied as a common argument, the release,
examined and hidden functions use the same menu record. This
is equality of functions, independent of whether the histories
that two executions actually reach agree. More explicitly, compiled
only extends keep and fixed with the same rootCells and supplies
the tree just displayed. SignedRow.menu sets the same point.
Signing.menu replaces payload. GenuineSource.template constructs
the gate from this one ordinary record. installedGate changes the
answer table of gateAtKey, whose families, release and other
ordinary fields come unchanged from that record. Attached.full
for the final swap keeps these projections. Thus at arbitrary
columns these data agree. The two keys, lastTable and actual
genuine addresses need not agree.

### Returning an order at the requested message

Use FirstTrial and HasOffer from ReaderPhysicalSuccess2752 and
the opens of orderAtOffer. A sufficient remaining interface is

~~~lean
theorem orderOfFirstTransfer {w : Trial Empty} {m : Message}
    {pair : Node × Node} {p : Uniform2752.Digest.Place}
    (top : evalWithAnswerFn w.h (Top.root Top.scanFull w.sk) = some pair)
    (transfer : ∀ (y : Paid) (a : BitVec 256),
      FirstTrial y w.sk m w.h pair a p → HasOffer y) :
    OrderAt w m pair p
~~~

Take the digest a from picked_at (mark pair) p and apply firstPaid
m top to that pick. Its ten fields in order give FirstTrial y.
Apply transfer y a to obtain v,t,out. Now apply orderAtOffer at
top with the key, message and place fields of FirstTrial and the
right branch of the hash disjunction. For that branch rewrite y.a
by the digest field and use the hash field. The arbitrary salt
and digest of the reference do not enter this witness.

Here is the reduction of transfer to the owner comparison. It
uses a common member satisfying the hypotheses of ReaderPhysicalFitted2752
and ReaderPhysicalEligible2752, including DirectGate.Fixed, CoeffAt,
Scheduled, Attached and Keeps. Let p be kept in w. Use the actual
trialKept equality or the Fits active projection to read ordinary
activity. In the new selector activity requires success and the
distinctness checks. Success yields the one chosen reading B at
p. Unpack OnSupport for that B to get x, Eligible x, Shot x B
and the equations on every present rank. The key and hash are
the first two components of B by Shot. Its place is p. Its
digest is x.a and picks p by selectPhys_some x.selected.
There is no requirement that this hash be the actual completion
at the current column.

By Shot.success unpack ReturnedOffer x v t. Keep the launch and
cut from that very existential, with its Front and AtSelection.
For y use physicalLaunchGoal at y and its FirstTrial.bank. The
step bound is 5833 and the cycle bound 6058. The steps give
Arrived at the right launch by the ordinary step constructor
as in paidSplit. The hash field puts y under firstHash. Changing
the one message preserves CoeffAt and Scheduled since it is
framed and both request classes are in G2752. The deep and
PublicAt equations are preserved by firstHash_off by permission
and bytes 0,4 respectively. This is precisely the firstHash
qualification in ReaderPhysicalEligible. Hence y is eligible at
the same member. Apply eligibleCut of NonceTopAudit2752 at
745f07621 to those two launches, left cut, right arrival and
the two eligibility proofs. Retain the right cut and equal carry.

For the owner use the two U equations of eligibility at p and
the common ordinary vector. On every present rank of B the left
physical vector agrees by OnSupport and the right one by fitted
ReplayLive at firstHash. Restrict the latter only after deriving
it at the actual right completion. The physical comparison now
starts at these two cuts with the same carry. Both initial flags
are cleared as specified by the respective front construction.
No equality of the whole physical caches is asserted. Apply the
one-sided synchronized suffix premise of ReaderPhysicalFitted
with this reference reading and these rank equalities. Its retry
alternative would contradict the retained left ReturnedOffer
by sameOwnerEnd. Its success alternative has enough budget since
1 + 33688579 + n + 84845 ≤ CYCLE_LIMIT follows from its stated
bound. ModelRun.won contradicts the right failure branch of ringSplit
using the three flags of the transferred cut. Thus HasOffer y,
as needed.

The synchronized suffix, including mixed traversal outside the
two sides, is still a section 2 input. This argument discharges
the matching of its two endpoints and the use of its conclusion.
In particular it never tries to project this unconditional
transfer from ShotTransfer restricted to an already issued receipt.

## 7. Completing the grid arguments on routed rows

Use astra-w22-nonce 0273e681c and TransportedMember2752 at
d652d06dd for the hash parameter. Here is the specialization of
ReaderInstalledCatalogGrid2752 at 113930c70. It requires the
following changes when combined with the newer reader definitions.

### Order of construction

For rows 4.5.4, 4.5.4.2.8.1, 4.5.4.2.8.1.2 and 4.5.6 the following
scan_route and §8's Trial-indexed OnIssued and outputOfIssued are
proposed interfaces. The argument requires the traced receipt and
comparisons on that very issuance. On bramcohen/astra-w22-nonce
at 9882a9262b use Uniform2752NoncePoolIndex.lean lines 90, 95 and
101 for destinationAt, secretAt and commonCoins. The earlier
4.5.6 pin 0273e681c also has destinationAt in that file at line 90.
Uniform2752NoncePoolCount
uses these results. ReaderInstalledRunGrid2752 line 50 supplies
activeTop there. The picked_words step in NonceLowerCallback2752
and NonceLowerReceipt2752 is on paper. TransportedMember2752 and
ReadPathFields2752 are notes on bramcohen/astra-w23-census at 30266bf139.

Start with the input rows r having selector none. Write S r for
scanRows r rules hb, using the matched ordinary table throughout.
Let L t be the chosen catalog lookup. At t form

    R t = Routed.table ((S r t).signing.pair) ((S r t).menu.active) (L t).

Set r' t to r t with only signing.rows replaced by R t.
In the context of Uniform2752NonceTopInstalled, the desired
commutation for arbitrary ticket tables is

```lean
theorem scan_route (f : Member F T a D R → TicketRow.Table)
    (t : Member F T a D R) :
    let rs := fun u => { rows u with signing :=
      { (rows u).signing with rows := f u } }
    let x := scanRows rows rules hb t
    scanRows rs rules hb t =
      { x with signing := { x.signing with rows := f t } }
```

Unfold scanInput. The raw, memberScan and held have no rows
argument. Both keep and fixed add exactly held. The inner pair
update commutes with replacing rows. In ordinaryVector, the only
projection taken from scanInput is seed, unchanged. In poolInput
the rule arguments are raw and coinAt, the cache uses ordinaryVector
and the hide uses the fixed ordinary hash. Thus every selected
field except the carried row is unchanged. In grantSource the hide
is recomputed from the same data. Finally MenuSource.build uses
the same raw and table in UpperWalk.undo, installs the cache into
the same input and preserves the signing record. This gives the
displayed equality by field reduction, including profile, cap,
active, pair and selector. In the transported version replace
ordinaryHash and tab together by their fixed functions of the
member, before this calculation.

Apply funext with f = R. This identifies S r' with routeRows
(S r) L. Rewrite the whole dependent application by this equality.
In particular use scanOfMembers r' for top and form the plan,
back, PoolReadout u and B on S r'. A path or mask theorem about the
unrouted draw cannot be transported by this equality. The order
here needs a preselected member index and raw/hash preparation
independent of f. It gives no circular definition of that index.

### Destination, key and coins

Take base z = (u.index z).1. Take dest to be destination with
PoolReadout.split, identity, shuffle, seed, cover sites, raw and
u.index as in Uniform2752NoncePoolIndex.destinationAt. Apply
u.destinationAt, u.secretAt and u.commonCoins literally to the
three arguments of catalogGrid. To check the projections let
t = u.pool i j ω. The base is (i,j,t.1,t.2.2), the middle
coordinate is unit and the remaining table is t.2.1. Substituting
in the inverse gives the original ω by symm_apply_apply and the
same i,j. The destination equation is (u.last ω i j).symm.
The key is key i j by reduction, without an assumption that
the top scan succeeded. For equal bases apply congrArg tape
and compose with u.tapeAt on the left and its symmetric equation
on the right. This uses the full coin ticket projection even
if several different tickets have identical output.

### Menu and prior

Use section 5's supplier on S r'. More explicitly, at the same u
feed poolFields on scanInput r' into grantInfo with messages,
secret and u.secretAt. From the resulting SourceData use
sourceEvidence and sourceBefore, then fromColumns with preBasis
as in measuredPopulation. These give the two premises ev and
origin of menusOfSupplier. In a version with restricted traces
replace the construction up to SourceData by its restricted
counterpart. The needed outputs are the same two premises.
Take a usable ω by ready_nonempty and w = (ω.val,0,0). Apply
menusOfSupplier at w with ω.property, eliminating the existential
to obtain rebuild and menus together. In menuOfCache the observed
hash is exactly (runTrial (S r') Q sites back inside z).h.
For equal snapshots at p, apply congrFun at each q in D away
from p and simplify the two if branches. This gives the local
read agreement for cacheOfSupplier. chooseObserved thus builds
one function of base, p and snapshot for all usable z, including
the actual chosen column. No uniqueness of complete cache states
or agreement of different trial paths is used.

To adapt ofCatalog, reduce PriorNode to AtNode via selector none,
keep the defaulted scan for runMatch and use activeTop act sign scan
for the successful top equation. The remainder uses CatalogPrior
as in §4. Pass this PriorEvidence and the recorded menu with the
three preceding equalities to runGrid. The construction needs
section 5's actual cache agreement and the live prior comparison
of §§1–6. It does not deduce either from equality of bases alone.

## 8. One traced output instead of universal placement

The witness carried by NonceLowerReceipt2752 at ac346cb6c
is existential. It cannot be substituted for an arbitrary r in
Routed.Placed. In §7 replace that premise in CatalogPrior by the
following local producer on the same active node, using the opens
of ReaderInstalledCatalog2752 and the additional A5 names Front,
Launch and Held. The projection can be indexed by the current
message, once and for all outputs of this invocation.

```lean
def OnIssued (w : Trial Empty) (m : Message) (get : Catalog) : Prop :=
  ∀ z, evalWithAnswerFn w.h (programs .sign (w.sk,m)) = some z →
    w.kept (w.place m z) →
    ∀ T, Arrived (tailEntry w.sk m) w.h T → Issued.Halt im T →
      readOutput sub.sizes sub.layout .sign T = z →
      ∃ (x : Paid) (s i d v u e a c t : MachineState) (y : ℕ)
          (r : Retained x d v e s i) (q : Pieces),
        x.sk = w.sk ∧ x.m = m ∧ x.h = w.h ∧ w.kept x.p ∧
        issuedKey w m z = ticket x ∧ ReturnedOffer x s i ∧
        LoggedAt x s ∧ Arrived x.entry x.h i ∧ Arrived x.entry x.h T ∧
        KeptHead r ∧ Front x d v y u e a c ∧ Launch x d v ∧ Held a c s t ∧
        get x.p (ticket x) = some q ∧ Matches r q ∧
        ∀ l, AlignedUpper q.upper l (r.pr.first (Attached.lower l))

theorem outputOfIssued {U₀ : Loc → Lab} {get : Catalog}
    (scan : evalWithAnswerFn w.h (Top.root Top.scanFull w.sk) = some pair)
    (g : Genuine w.h w.sk U₀) (hit : OnIssued w m get) :
    OutputRows w (table pair w.kept (assemble U₀ (supply get))) m
```

Introduce z, out, kept, T, run, halt, buf. Unpack hit at these
arguments. Continue from agree.project in outputOfCatalog, using
halt as stop. In detail project Matches, rewrite the bind of supply
by the catalog equation, convert Genuine by the two key and hash
equalities and use assemble_hit with this very r and log. Rewrite
the upper projection by part.upper = q.upper. Substitute the issued
key identity and pair = x.roots from the two successful scan results.
Use routed with the live place and found, then the given head, front,
launch and held, x.rootWords, both arrivals and halt, sources and
the saved link. This proves Visit. The remaining Evidence component
is still the order witness of §6. To avoid assuming a successful
scan before activeTop, the producer can take the successful scan
and InstalledAt as additional arguments after the node premise.

### Common producer of log and searches

Combine ReaderInstalledProducer2752 §41 with NonceLowerReceipt2752.
Fix the initial a,c of firstSeeksForward and retain its log.
Use AtPair x a c as the extra conjunct in LinkedSelection in
ReaderInstalledReceiptSelect2752. At its only introduction the
inner witnesses t,h,c' and the very same k,p,v and ChosenOffer
already construct AtPair. The log uses k too. On retry k.move keeps
the initial endpoints. Thread this predicate through the linked
budget, with a,c parameters to the recursive lemmas. In
orderBudget.finish change P, leaving Q = PaidOrder x. The successful
arm of ringSplitForward now retains the AtPair with the very
front that firstSeeksForward returned. Its failure arm is unchanged.

In launchSplitForward retain the three concrete stages of chain
as in NonceLowerReceipt2752 before projecting to RingCut. Thus in
ringSplitForward the hypotheses include those stages, and the
cut fed to firstSeeksForward is their own projection. Use the
residual-zero comparison with f.pre there and the headPrior
construction of that note on this front. Pair the resulting
KeptHead with its Search witnesses, Held from AtPair and the
log at this front. In paidOrdered and loggedPaidCallback carry
this extra conjunction on success, using the same selected x,s,i.
The failed branch of from_banked is unchanged. In loggedPaidHit
carry it through the salt, frame, pick and ticket rewrites, which
do not eliminate any retained data. This gives every field of
OnIssued up to the catalog equation and the two record comparisons.
No second elimination of ReturnedOffer.keptHead or call to receiptOf
is permissible for selecting r here.

### Nonces, opposite tips and ordinary paths

For a lower layer use the physical comparison to a stored successful
search with the same incoming target, as in NonceLowerCallback2752
470697a8f. The traced stages above provide the physical Search, flag
and Picked needed on the invocation side. On the record side store
the selected successful path only. Its comparison proof can retain
the realizing search without making it observable. At ht2 the input
is zero. At each subsequent layer apply the common target conclusion
before invoking the next comparison. Apply picked_words at j = 0
on the chosen side for offset 16 and the opposite side for 0 and 8.
Apply extractWord32 at zero and zeroExtend 64 to the former,
HT3.value to the latter. These equalities give the required
components of nonces and labels in SignHeadValues for 0,1,2.
For index 3 use ReaderUpperAcross2752 §§6–8 on the common top
placement. HT3.nonceValue uses exactly the same low-word rule.
The opposite top value requires both words of its own slot.

For the three lower ordinary ranges use picked_words at depth
count−(q+1)+1 as in NonceLowerCallback2752. For the top range
use the opposite slots of ReaderUpperAcross2752. Insert these
pairs into the path in the reverse cursor order of §3 and use
ReadPathFields2752 at 21f02827a. For the fifth range use the
selected owner ancestry comparison separately. If the exposed
path stores only decoded numeric observations, use §2 instead
of asserting equality of raw pairs. Equal quotients alone do not
imply equal words. The existence of the stored successful search
for each used layer with the required comparison hypotheses, and
the owner ancestry and selected cut comparisons, remain physical
premises.

## 9. Single-sided bank values for the issued producer

Use NonceUpperMarks2752 at 7b31a5b38. Apply its strengthening
of bankWinner to follow_banked in R9aPaymentScan2752 for §8.
Replace ScanB by ScanKept in the scanner and in the payment
premise. Carry BankFrom x.tree on the failed path using x.old
as the intermediate state. In particular do not project
f.topBank.move kept down to small in ringSplitForward, and keep
record.top on lower failure. The two existing failure equations
for the visit make no use of the discarded proof component.
Use the same successful x with PaidKept.ofScan. In the initial
case use the boot_front calculation of Returned.initialKept for
the same scan state as arrivedBank. Construct the initial
BankFrom by the keptBoot and first_mem proofs there. This avoids
identifying the endpoints of two unrelated existential boot paths.

The following refinement of the paired application identifies
each value against the normalized array. Use X(b,d,k) of
NonceUpperMarks2752 at the selected leaf, with b = ht0, ht1, ht2.
It ranges over complete 129-bit nodes. Define lowerRecord X to
be the record of X.extractLsb' 0 64, X.extractLsb' 64 64 and the
64-bit encoding of its high bit. Then for d < LowerLeaf.chains b
and k ≤ LowerLeaf.rounds b the target at the retained callback is

    Reveal.lowerValue (r.revealAt b)
      (LowerLeaf.markAddr b (LowerLeaf.slot b d k)) =
        lowerRecord (X b d k).

Use head.bufferAt b with its chosen equation to choose the
difference-zero leaf. In the selected ViaMarks induction record
the exact node at every round, as in NonceUpperMarks2752. The
step at k saves the live node before its turn. The endpoint is
the separate save at rounds, also when the selected digit is zero.
This gives MarkRead at r.callback b. Transport it by head.carry
at this b. As in KeptHead.fieldEq use mark_nat, with slot_lt
at hd and hk, for every relative offset up to 16. MarkRead.move
then gives the same assertion at r.revealAt b. Apply
FoldRound.Represents.parts and rewrite the three fields of
Reveal.lowerValue. This argument uses the full third limb,
without inferring it from a truncated comparison of byte strings.

* At b = ht0 the state r.revealAt b is s. Setting x17 to obtain
  tipAt r changes no memory. The address is 0x800000 +
  24*(54*d+k). Therefore the bank component of Matches follows
  by taking k = 53 − decoded q.answer d, for any q.answer.
  Matching that answer to the winning offer remains separate.
* At b = ht1 the state is r.pr.zero.first, the address is
  0x810000 + 24*(43*d+k) and the reveal layer is ht0.
  At b = ht2 the state is r.pr.one.first, the address is
  0x820000 + 24*(54*d+k) and the reveal layer is ht1.
  Use k = m.cut l d for the reveal layer l. Subtraction from
  width−1 ensures k ≤ rounds even before validity of the digit.
  These are exactly the first two cases of placed.
* At reveal layer ht2 use TopRun.marks with the retained PaidKept.
  For d < 22 use width 42 at zero, 43 otherwise, and k = m.cut ht2 d.
  The count at 0x1100 is the selected top leaf by TopRun.field's
  position equation. Thus Top.offset there plus k equals
  LeafMark.index at this leaf, column and round. In HT3Disclose.Stored
  take both low equalities and apply zeroExtend 64 to the word32
  equality at high, as in stored_iff. These are exactly the three
  fields of placed, now against HT3Disclose.record at the ideal
  leaf node. Use HT3Coeff.leaf_eq and the pre-endpoint list of
  NonceFullPass2752 to identify this node with the common
  reference node, including the short column.

For the selected field of AlignedUpper use ReaderUpperAcross2752
§9 with the stored successful path. Apply its final common-state
digit observation when comparing two uses of a single stored path.
The three choices of k consequently read the same normalized
nodes in both trials. The single-sided equalities above prove
the cells fields, including the owner bank after its answer is
identified. The hypotheses are the actual routed reference path,
the canonical array from the Scheduled and CoeffAt comparison and
the selected physical buffer calculation, as in NonceBuilder2752
and NonceUpperMarks2752. Only the selected entries are read into
the catalog, regardless of the larger range used in this proof.

## 10. The concrete exposed catalog

Use ReaderNormalizedControl2752 at 0302c3a56 for this route.
This specializes §8 and supersedes the universal OrderAt
requirement by ReaderMaskPlan2752 at 053469025. Use the
successful-pack convention of ReaderVisibleGrants2752 rather
than granting an absent response as in the early §3 discussion.

At each member take the upper successful projections and
singletons in the fixed partition of UpperLaw §§3–4. Store
the ordered successful tree and judge data once at their
address, conditional on enablement by the ancestor records.
The HT3 projection contains the winning pair. Go down from
HT3 to HT0. At an enabled child calculate the parent path
on the selected tree and its target. This gives the unique
input e of the child block. Use the recorded successful
projection at that input, absent on the singleton branch
with no success. For each owner use the normalized trace
at the resulting target. Store its winning pointer tree,
linked lists and selected full offer answer on success.
These are finite data extracted at the prepared member.
Neither extraction searches the installed completions.

Given p and key (u,y), convert y to its 256-bit word.
Reject unless pick on the exposed pair gives p and p is
active. Compute the four indices from the consecutive place
fields, the profile, row and turns from the route, and cuts
from the rank as in ReaderVisibleGrants §6. Require the four
successful records on this path and the selected owner
ancestry. Require the successful screen certificates and
bounds for all requested indices. Missing records give none.
There is at most one selected record per address because
the upper partition uses one copy of each successful
projection and the owner trace has a unique first exit.
Repeated physical visits are not separate catalog entries.

Construct q : Pieces as follows.

* At the selected owner entry follow side 1−u₀ and read its
  node at digit zero's degree into half. Follow side u₀ and
  then quarter 1−u₁ at digit one's degree into quarter. Here
  u₀,u₁ are the first two turn bits. Use the three limbs in
  memory order of §9. At degree zero of a half take the
  fixed endpoint. Set ring to the nonce of quarter u₁ under
  side u₀. Pointer arithmetic is not used as an index across
  physical runs.
* Set answer to the full accepted owner reply. At j : Fin 21
  set bank j k to the §9 triple at the selected leaf's
  column j if k = 53 − decoded answer j, and the zero triple
  otherwise. Set upper.answer l to the full accepted answer
  of the child invocation for layer l. Define upper.bank
  similarly for j < Attached.count l at
  Attached.width l j − 1 − selectedDigit l (upper.answer l) j.
  For every other argument use the zero triple. This
  totalization does not inspect an undisclosed mark.
* Use the four path tip nonces in the order of nonces r.pr
  and the two words of each opposite tip in the order of
  labels r.pr. Follow the HT3, HT2, HT1, HT0 and owner paths
  in descent order, writing the opposite word pair at
  index 35−i of path for the ith ordinary sibling. The
  five lengths in §3 sum to 36, so this assigns exactly
  one value to each path position. Apply Pieces.parts.
  The remaining low entries and the public root projection
  are supplied by assemble at this same key as in §8.

For a formal uniqueness interface in the opens of
ReaderInstalledPieces2752 use the following, with the
namespace of Pieces in scope.

```lean
theorem parts_ext {a b : Pieces}
    (up : a.upper = b.upper)
    (lh : a.half = b.half) (rq : a.quarter = b.quarter)
    (ans : a.answer = b.answer)
    (bk : ∀ j, a.bank j (a.cut j) = b.bank j (b.cut j))
    (ring : a.ring = b.ring) (nonce : a.nonce = b.nonce)
    (tip : ∀ j, HT3.value (a.tip j).1 (a.tip j).2 =
      HT3.value (b.tip j).1 (b.tip j).2)
    (path : a.path = b.path) :
    a.parts = b.parts
```

By path the pathValue functions are equal. Split on the
common bound. The absent case is reflexive. In the present
case use congruence of some and of the Parts constructor.
Use up, lh, rq, ring and nonce by substitution in their
fields, funext and bk in bank, funext and tip followed by
division congruence in leaf, and Subtype.ext in siblings.
The ans premise is redundant given bk as stated. For up
use equality of the three accepted answers. This gives
equal cuts, so at each bank argument either the common
default applies or the two reads are at that cut.

## 11. Match the chosen receipt and compare two copies

Fix the traced receipt of §8 at an actual successful kept
output. The initial scan gives a success cylinder at HT3
on the actual whole table. Under the placement agreement
the completed table lies in the prepared success cylinder
if one was recorded, since every listed request was fixed.
A singleton kept the entire table, so a genuine success
would itself supply a success projection there and exclude
the unsuccessful singleton. Two different successful
projections intersecting this completed table have identical
ordered histories by UpperLaw §3.2. Thus the stored path is
the actual path. This is an argument about completed trials,
not a test during catalog construction.

Induct down the other three upper levels. The parent path and
target just identified give the actual input e. Use the same
intersection argument on the child, retaining the full accepted
judge answer, the side order and the selected ancestry. At
each stage the initial endpoints agree by scheduled calls,
and the order of trials and callbacks up to the winner agrees
by the common-request argument. The selected child supplies
the judge answer for its parent. In particular LastAccepted
in ReaderUpperAcross §9 identifies the winning **full** word,
so the actual Completed and Back witnesses supply
AlignedUpper.selected. Apply §9 here to the bank read at
each selected cut, using Reveal.Top.offset on the short top
column too. This gives AlignedUpper.cells.

At the reached owner use Rebase §4.1 on the very launch of
this receipt with the incoming target just identified.
ReaderNormalizedControl §3 yields the selected indices and
the same final offer reply. Apply the one-sided pointer
calculation of NonceOwnerMenu2752 at f6c10d262. The two
half pointers, then the two child links, are those of the
winning entry. History.halfStored and quarterStored identify
the two marks at the actual capture degrees, and Unchanged
at 48 identifies the nonce. The input bits and degrees
are exactly §6 of ReaderVisibleGrants. This gives left,
right, ring and answer of Matches. Apply §9 here at the
owner cut for bank. The ordinary sibling branch of
NonceOwnerMenu and the four earlier paths of §8 give
path at every index by the reversed indexing above.
The corresponding tip and nonce calculations in §8 give
the remaining two fields. Thus Matches.project also
proves the path guard succeeds. The assembled low fields
use Genuine and LoggedAt as in outputOfIssued. This
yields the actual selected entry even if a hypothetical
unissued ticket would have failed an index guard.

With two supported copies at the same exposed member and
ticket apply this argument separately at their own launches
and scan states. Both read the uniquely indexed catalog.
The required comparison is through that value, using
parts_ext when stored words have other unused extensions.
Only tip values need agree before division. No equality of
scratch pointers, elapsed times or unused bank entries is
inferred. At equal literal ticket the same digest fixes the
same primitive sends. Low marks are the guard and mates,
middle marks are the two sends of ReaderVisibleGrants §6,
and upper marks are the four winning cuts. A successful
current issue therefore authorizes every nonpublic mark it
uses. The availability predicate for a prior successful
issue is precisely the union of these same suffixes. Failed
and unissued tickets contribute no prior release.
