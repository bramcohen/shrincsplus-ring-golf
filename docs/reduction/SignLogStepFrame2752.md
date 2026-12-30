# Lower search frames and residual cycles

Use the deterministic machine rules of 3015b148f and their framed
versions at 74cc93efb2. Work in Alias29.U2752.LogHeap.Logical.Traverse,
opening Signer.Scan.Attached.Route.LowerCall for Preserved. The search
stops before the offer callback. It starts after frame installation.

## A necessary cost correction

The unmodified per-edge requirement with loopsOnly 2616 is too strong
for an indexed miss. Consider the helper with 256 distinct nodes, all
having the reply low limb but a different high limb. For example take
reply zero and the 256 high limbs m,2m,…,256m for the root modulus m.
They fit within the 56 bits above the low limb and give the same
residue zero. The test in SignLogHeadCompare2752 takes five steps at
each node. The first 255 nodes take two debit and three follow steps
each. The last takes two debit steps and one miss jump. The helper
entry takes seven steps. Including the pair preparation, reply, store
head and JAL, its ordinary charge is

    13 + 14 + 32 + 1 + 7 + 255·10 + 8 = 2625.

The hash contributes blocks separately. This is a local path example
under the chain and counter premises, without a claim about its
frequency. The existing step count still fits. The 11 instructions
of reply cost 14 and the 17 of head cost 32. The indexed_exact
upper bound 2567 gives the sufficient residual bound 2627.

## Statement

Keep the old ledger and expose the correction only on the terminal
nonroot edge. For a full seek this is harmless slack. In the following
schema image denotes SignerLog.image, and variables have the types
in SignLogHeapSearchDet2752.

~~~lean
def queryBlocks (qs : List Query) : ℕ := (qs.map (fun q => q.blocks)).sum

def StepFrame (h : Hash) (s t : MachineState) (qs : List Query) (d : ℕ) : Prop :=
  HeadFrame s t ∧ Preserved s t ∧
    FixedSegment SignerLog.image h (Eq t) s (queryBlocks qs) d

def extra (c : Config) : ℕ :=
  if c.phase = .stopped ∧ c.H.active ≠ 1 then 11 else 0

def FrameDet (l : Layer) (I : Inputs) (h : Hash) (Offer : Heap → MachineState → Prop)
    (Inv : Heap → Ledger → Prop) (c : Config) (s : MachineState) : Prop :=
  let u := succ l I h c
  lex3 (rank l) u c ∧
    ∃ t k, RealS l I Offer Inv u t ∧
      Prefix SignerLog.image h (SignerLog.Scan.TargetStages.stop l) s t k ∧
      TracePrefix h (SignerLog.Scan.TargetStages.stop l) s t k (queries l I h c) ∧
      StepFrame h s t (queries l I h c) (u.L.steps - c.L.steps + extra u) ∧
      k + c.L.steps ≤ u.L.steps

theorem step_frame (B : Books l Inv)
    (offer : ∀ H t, RootHit l I H t → Offer H t)
    (c : Config) (s : MachineState) (r : RealS l I Offer Inv c s)
    (nd : c.phase ≠ .stopped) : FrameDet l I h Offer Inv c s

theorem search_det_frame (B : Books l Inv) (at0 : AtSeek l I H s)
    (inv : Inv H L) (sh : Shape l H none) :
    ∃ n t k, let c : Config := ⟨H,.seek,L⟩
             let u := (succ l I h)^[n] c
             u.phase = .stopped ∧
             (∀ m < n, ((succ l I h)^[m] c).phase ≠ .stopped) ∧
             Outcome l I u.H t ∧ Inv u.H u.L ∧
             Prefix SignerLog.image h (SignerLog.Scan.TargetStages.stop l) s t k ∧
             TracePrefix h (SignerLog.Scan.TargetStages.stop l) s t k (trail l I h c n) ∧
             StepFrame h s t (trail l I h c n) (u.L.steps - L.steps + extra u) ∧
             k + L.steps ≤ u.L.steps
~~~

FixedSegment is an upper-bound predicate. Use the exact block sum
as its index and weaken only the residual. The separate Prefix and
TracePrefix identify the actual endpoint and calls.

## Construction before erasure

Use open scoped Classical for the phase test. A local store fact
takes any word x outside [0x2000,0x2060), unequal to the frame base,
outside the fresh slot and unequal to every old flag actually written.
Do not impose alignment on Safe words.

* Seek, row and resume keep Plain.steps, already Steps at unit cost.
  Seek changes no memory. For row use keep away from addr active+24
  whose natural value lies in [0x92000,0xb1000). Compose the six
  resume instructions with the row. The row costs at most 4n+18
  for its scan allowance and the root at most 27. Use the actual
  hit prefix when booking a partial scan. The existing step bound
  suffices on all Plain edges.
* In insert_sharp and stored_root the internal early lemma already
  uses the disjunction on packet addresses. Retain it through the
  final keep instead of specializing immediately to the upper arm.
  The same change works at vmem in root_miss. In tip_stored the
  argument lo in the keep proof is unused. Preserve its low-address
  conclusion as well, then compose with Reduced.frame.mem across
  the draw. A register-only restore has identical memory.
* Instantiate these facts using list_span, list_step, room and
  twinLt. Every written record word is at least 0xc0000 and below
  0xfcf000, including offset 24 of a twin. The frame base lies
  between 0x92000 and 0xb1000. Both ranges are outside Safe and
  HeadFrame. The extra indexed link uses Appended.lay.dlo and dhi.
  Since capacity ≥ 13, 32·capacity+512 ≤ 72·capacity. Thus
  alignToDword d lies inside the same array bounds. Use kd with
  x ≠ alignToDword d, since kd' would require x aligned.
* For pair preparation keep the branch and twelve transferred steps
  in pair_prep'. At the hash use the very fetch, mode, valid and
  input equalities used in pair_call'. Keep the first projection of
  Walk.transfer and slice_run wherever the old proof uses only Quiet.
  On a deep match reply_new costs 51. scan_new adds at most 7n+2
  and finish at most 6, hence 13+51+7n+8 ≤ 160+7n. On indexed
  success use 13+14+32+1+(10r+10)+6 ≤ 160+10r+5. On failure use
  the bound above with no finish.
* At a tip retain 30 setup cycles and the first hash. For the two
  upper layers also keep the 15 steps in extra_run and second hash.
  parse_run costs 16. store_plain costs 37. scan_new and finish
  cost at most 7n+8. Total at most 106+7n. The block sum follows
  by rewriting each hashInput with the corresponding query equality,
  including the second query formed from the first answer.

## Iteration and size

Use FixedSegment.bind at Eq and queryBlocks_append. Run induction
on the length of the live prefix with the source generalized.
For a successor with nonempty tail, its first destination is live,
so extra is zero there. For a singleton stop after the first edge,
using the identity suffix with zero charge. Ledger monotonicity from
each step bound makes the differences telescope. Use search_det for
the first stopping index, reconstruct the framed run at that index
and apply stopped_out to its own endpoint. This avoids equating
existential machine witnesses. For the cost theorem the nonroot
slack 12·320−760 exceeds 11 even after allowing the 18 difference
in phase normalization.

Estimated additional Lean lines, retaining older theorem signatures
by projection or parallel declarations, are 100–160 for composition,
150–250 for memory ranges and low stores, 200–350 for cycle witnesses,
200–350 for the seven deterministic rules and 80–140 for iteration.
Total 730–1250 depending on which intermediate tuples can be shared.
