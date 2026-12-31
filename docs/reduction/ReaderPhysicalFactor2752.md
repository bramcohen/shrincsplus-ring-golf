# Sharing the traversal at 2.4.3

This specializes the reuse proposal in ReaderPhysicalBudget2752.
The two instantiations differ at the tip and in the public answer
hypothesis. Use SignLogA5Induction2752's opens and variables in
Live. Use AcrossBudget from ReaderPhysicalTraversal. Write AcrossWalk
for OwnerWalk with its modelRun field at g and physicalRun at x.h,
keeping the two ordinary frame fields. This concerns implementation
of the conditional argument only.

## One indexed induction

~~~lean
inductive AtBoundary (x : Paid) (h : Height) (L : Finset (Slot h))
    (s t : MachineState) : ℕ → Prop where
  | seek {A c : ℕ → ℕ} {j : ℕ} (node : Seeking x A c L s t j) :
      AtBoundary x h L s t (rank A c L s j)
  | fresh {A c : ℕ → ℕ} {j n : ℕ} (row : NewRow x A c L s t j n) :
      AtBoundary x h L s t (rank A c L s j + suffix n 0)

def Final (x : Paid) (a b : MachineState) (L : Finset (Slot h))
    (i j : MachineState) : Prop :=
  SuccessAt x a b i j ∧ ∀ z ∈ L, Cache.Hot i z

def Guard (x : Paid) (g : Hash) (D : MachineState → Prop)
    (P : MachineState → MachineState → Prop) (s t : MachineState)
    (U V : ℕ) : Prop :=
  D s → AcrossBudget P x.h g x.p s t U V

def TipRule (x : Paid) (h : Height) (a b : MachineState)
    (g : Hash) (D : MachineState → Prop) : Prop :=
  ∀ {A c : ℕ → ℕ} {L : Finset (Slot h)} {s t : MachineState} {j : ℕ},
    D s → Held a b s t → Seeking x A c L s t j → h.count ≤ j →
    endAt s j < limitAt s j →
    ∃ (u v : MachineState) (len : ℕ) (K : Finset (Slot h)) (m : ℕ),
      AcrossWalk x.h g x.p s t u v len ∧ L ⊆ K ∧
      NewRow x A (bump c j 1) K u v (j/2) m ∧
      rank A (bump c j 1) K u (j/2) + suffix m 0 + len ≤ rank A c L s j ∧
      0 < len
~~~

Use the following theorem with Packets.w0 in scope and the same
permitted as in ReaderPhysicalPublic. The public argument is phrased
at packet level to avoid importing Eligibility into A5.

~~~lean
theorem sharedRun {g : Hash} {D : MachineState → Prop}
    (f : Cross x d w target y z a b) (launch : Launch x d w)
    (init : nextBank .ht0 x.v) (eq : h = height x.p)
    (extend : ∀ {s u n}, Prefix image x.h ownerStop s u n → D s → D u)
    (pub : ∀ Q, permitted (.leaf x.p) Q → Q.1 = 0 →
      (w0 Q % 256 = 4 ∨ w0 Q % 4096 = 1280 ∨ w0 Q % 4096 = 1536) →
      g Q = x.h Q)
    (tip : TipRule x h a b g D) (held : Held a b s t)
    (atCut : AtBoundary x h L s t B) :
    Guard x g D (Final x a b L) s t
      (B + 40*slots s + credit s) (B + 40*slots s + credit t)
~~~

Induct strongly on B generalizing L,s,t. For any K containing L
map Final K to Final L by restricting its second field. This maps
Guard by applying the input implication, keeping the same endpoints,
lengths and walks and mapping just the success disjunct. Retry is
unchanged. Likewise weaken allowances pointwise. For prepend use
the left prefix twice. First apply extend to obtain the input to
the tail. Then compose the resulting runs and retry frames exactly
as in pairBudgetFor.prepend with goodTrans at g. This works with
unequal lengths too. For an AcrossWalk the two quiet frames give
credit preservation and left slot preservation as in Within.prepend.

Thus the induction hypothesis takes a strictly smaller bound,
Held and AtBoundary and returns Guard at the new live set. For
a tip open Guard once, invoke tip, and use its final two fields
to obtain strict decrease. Apply the induction hypothesis to the
fresh row and the advanced Held, restrict along the returned subset,
prepend and supply the original D proof. Here len includes the six
test steps. The other seek and fresh branches of Seeking.run and
progress use the identical descent, paused, full and match cases of
ReaderPhysicalTraversal with the same L. In particular no projection
of a bare Boundary is used to guess the live set.

Keep the whole match and bucket continuation at the predicate
Final L. At a dry transition produce the model walk at g from
the actual empty-query Steps. Retain the old dry walk at x.h too
where the scan record requires it. For a join or offer use pub at
the packet identified in ReaderPhysicalPublic. This permits the
right Done in PairedHit to retain x.h at the query. In the again
branch request a Guard from the continuation after reload. Prepend
reload and then the two offer runs using the prefix from the left
goodTotal. Hence D at the post-offer state comes from extend even
if the reach record omits that prefix. In the empty branch prepend
the empty move and scan to the guarded seek. Neither branch assumes
a path back from the end of a continuation.

For a hit keep the witness used by Origins.onHit. Its pairedBook
has precisely L. For z in L take the pre-offer left hot fact from
that book. Rewrite the flag using (Cache.Keep.offer L done.frame).flags
at z, where done is the left callback. This proves Final without
any appeal to the induction hypothesis. All debits and list
inductions are those of ReaderPhysicalTraversal, since neither
Guard nor Final changes the run lengths.

## Dependency order

1. Prove a detailed diagonal tip lemma by keeping the witnesses
   in Seeking.tip and tipReturn, including the actual BornExtended
   result of tipRun, its root birth, and the enlarged K. Compose
   the test walks with tipRun. Its growth gives inclusion. The
   returned parent has index j/2 by the popped source equation.
   rankTip gives the displayed debit and the test gives positivity.
   Erase the birth information to obtain TipRule at g = x.h and
   D constantly True. No preview is used here.
2. Instantiate sharedRun with this rule, trivial extension and
   reflexivity. For the ordinary Progress interface ignore its
   smaller argument, case split the supplied Boundary to expose L,
   reconstruct AtBoundary and project Final to SuccessAt. At equal
   hashes AcrossBudget unfolds to pairBudgetFor. This also supplies
   the existing pairedSeeksHit via initialBudget.
3. For Preview keep the *detailed* diagonal tip result instead.
   Apply the diagonal sharedRun to its fresh boundary at K.
   Final K covers every slot of the retained birth at the typed
   endpoint. Exclude retry and identify that endpoint with the
   fixed left return as in ReaderPhysicalPreview. No inclusion
   parameter has to pass through all intermediate continuations.
4. Take D s to be existence of a physical prefix from the fixed
   cut to s and extend by Prefix.trans. At each sought tip the
   argument D s enables step 3 on the same pair of states. Apply
   Cold and Public at those supported ranks to construct the
   mixed TipRule with the same rank calculation. Instantiate
   sharedRun again, using the public classification to supply pub.
   At the initial boundary use the physical front prefix and
   project Final to SuccessAt.

The only invocation of sharedRun in constructing a tip rule is
the already proved diagonal instance in step 3. The shared theorem
itself has a rule parameter and does not invoke Preview. This
ordering permits a single traversal proof even if the legacy
interface remains a separate wrapper. The byte and time savings
in ReaderPhysicalBudget remain estimates pending elaboration.
