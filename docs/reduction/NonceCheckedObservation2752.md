# Successful checked observations on a focused input

ReaderNormalizedStart2752 §§2–3 at b4e60d4d9, using the successful
event formulation approved for the direct cache. Work in Count.Ordered
with Measure.Owner and Issue.observe. Keep the owner decision first
zeroExit independent of all checks below.

~~~lean
def zeroExit (s : MachineState) (_ : ℕ) :=
  (∃ l : Height, s.pc = resume l) ∧ s.getReg .x10 = 0

def result (p : P) (h : Hash) (b : MachineState) (n : ℕ) :=
  endpoint p b (observe (sub.image .sign) h cut n b).1

def Checked (p : P) (h : Hash) (b : MachineState)
    (upper : Prop) (allowed : Snapshot p → Query → Prop) (n : ℕ) : Prop :=
  At zeroExit h b n ∧ upper ∧ (result p h b n).Covered ∧
    ∀ j ≤ n, ∀ q ∈ reads h b j, allowed (result p h b n) q

def checked (p : P) (h : Hash) (b : MachineState)
    (upper : Prop) (allowed : Snapshot p → Query → Prop) : Option (Snapshot p) :=
  if e : ∃ n, Checked p h b upper allowed n then some (result p h b e.choose)
  else none
~~~

Here b is the normalized start, h the focused hash. In Lean qualify
Issue.observe to avoid the ordered slot function. The allowed test
is the local public test or a dependency of a present rank.
Upper records higher presence. Fix both before checking the trace.
For n satisfying At, any other index satisfying At equals n,
since either strict inequality contradicts the later exclusion
using the earlier Hit. Consequently a Checked proof determines
checked exactly. Conversely unpacking a some result gives a
Checked proof with the result equation. Any absent first success,
including a zero return before any hit, or absent higher data,
gives none. A failed check at the only successful index cannot
be bypassed by choosing another time.

For a reached launch at n, retain the actual prefix and the first
hit exclusions. Its endpoint equals the one used by result by
exact_prefix. To replay Checked from h to g, require the same
start, higher presence on the right and, for each allowed query
at the left result, equal answers and permission on the right
at that same snapshot. For each j ≤ n the last clause of Checked
therefore gives agreement on reads h b j. Apply at_iff, and
same_reads at each j for the ordered query lists. At n use the
prefix in Hit and prefix_iff to identify both endpoints with
the original witness by exact_prefix. Hence Covered is unchanged
and the right trace passes the query check. Uniqueness then gives
the same some result. On the inactive comparison use equality
of the whole focused input and tests by substitution. There is
no inference of successful validation merely from a mask bit.

## The finite query predicate

Use the explicit lists of ReaderNormalizedStart2752 §3. Encode
one initial request and seven trail requests by Option (Fin 7).
The canonical pair Z₀ at every site is (0,0). At a half the
initial request is joinPacket with the two step-seven tips.
At a quarter it is packets at Z₀. The other seven are stepPort
at that rank and step in the corresponding row.

~~~lean
def dependency {p : P} (l : Width.Labels (width p) Alphabet) (o : Owner p)
    (t : Fin 6) (i : Rank p t) (k : Option (Fin 7)) : Ring :=
  if h : t.val < 2 then
    match k with
    | none => joinPacket p (hs o t h) (Width.tip l o t h i false) (Width.tip l o t h i true)
    | some d => stepPort p 0 (halfSite (hs o t h)) d.val (l o t ⟨d.val,by omega⟩ i)
  else
    match k with
    | none => packets p (fun _ => (0,0)) (cell o (Nat.le_of_not_lt h) i)
    | some d => stepPort p 1 (siteIndex p (qs o t (Nat.le_of_not_lt h))) d.val
        (l o t ⟨d.val,by omega⟩ i)
~~~

Use direct public queries restricted to row2752 q = some (.leaf p).
This implies Away z q for every z ≠ p by injectivity of Addr.leaf.
Allow that public case or an existential owner, sector, present
rank and request index k whose dependency has ringQuery equal to q.
For any two vectors agreeing at all steps on present ranks of the
same snapshot, dependencies at present ranks are equal. Split on
sector and k. At a step use the agreement at that step, at the
quarter base use reflexivity, and at the half base use agreement
at the two present children supplied by Snapshot.presentBranch.
Transport each existential with its original indices. Apply
checkedReplay with the answer equality on the left allowed set
and this transport. The raw result has no dependency on this
validation. The full answers remain to be supplied by the
installation comparison.

## Focused input

In Count.Ordered implement ReaderNormalizedStart2752 §2 on the
full ordinary hash before taking the decision. Use

~~~lean
def canonical (p : P) : Zeros p := fun _ => (0,0)
def lowAt (p : P) (q : Query) :=
  ∃ r : Ring, r.p = widen (packed p) ∧ (r.row = 0 ∨ r.degree.val < 7) ∧ q = ringQuery r

def focused (p : P) (z : Zeros p) (h : Hash) : Hash := fun q =>
  if e : ∃ j, ringQuery (packets p (canonical p) j) = q then
    h (ringQuery (packets p z e.choose))
  else if publicAt p q ∨ lowAt p q then h q else 0
~~~

The first test has a unique index by ring_inj and injectivity
of packets. A quarter has row one and degree seven, so cannot be
low. A ring has low byte 231 by ring_low and Ring.bound, whereas
a direct query has low byte zero or four. Thus the focused hash
has exactly the genuine full quarter answers at canonical packets
and the original full public and low answers. All other entries
are zero by construction. Use leafLabels with the low comparison
and substitute the full tuple to get vectorAt equality at every
rank. No relation between different installations is used here.

Under Attached, Keeps, bank inclusion, DirectGate.Fixed, inactivity
and RecordsLeaf, rewrite physicalZeros by actualZeros and the
quarter equation. Compare focused functions pointwise. At the
canonical test use inactiveQuarter, at public use DirectGate.read,
at low use readRecorded with inRecord and RecordsLeaf, and otherwise
use reflexivity. Equality of inputs works even for absent,
unsuccessful or rejected observations.

## Active focused replay

Use ReaderPhysicalNormalizedSource2752 at d8f0aeca2. In the
variables of Uniform2752NonceActiveVector define

~~~lean
def observed (p : P) (z : Zeros p) (h : Hash) (b : MachineState) (upper : Prop) :=
  checked p (focused p z h) b upper (allowed (vectorAt p z h))
~~~

At fixed b take a successful ordinary result r. Require higher
presence on the installed side, DirectGate.Fixed and ExaminedRank
for each present rank of r under the same Attached, Keeps and
bank inclusion. The goal is the identical successful observation
at physicalZeros sk H p and H.

For each dependency of a present rank compare the two full focused
answers. At a quarter base substitute physicalZeros by actualZeros
and the attachment, then use focusedQuarter on each side and
readExamined on the initial visit in the quarter clause of
ExaminedRank. Every remaining dependency is low. For a half
base unfold vectorAt, rewrite both tips by tipValue and obtain
the pairRead of the half clause. Its row is zero. For step k
unfold labels in the relevant branch. This gives the stepPort
in the corresponding TrailVisits at index k, degree 6−k.
In all three low cases use focusedSame on both sides and
readMiddle on that visit. At a public query use focusedSame
and DirectGate.read. Thus replayAllowed has the needed full
answers. Its other premise is the symmetry of examinedVector
at each present rank. In the inactive case substitute the
whole input by inactiveFocused and the vector by inactiveVector,
with the same higher presence proposition. No endpoint is
required on the inactive side.
