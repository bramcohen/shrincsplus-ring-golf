# Preserving the three saved words during lower search

Use the rule proofs at 3015b148f, also present at f849888fba. The
frame is local to one lower search. Starting the search and invoking
the offer callback have their own memory contracts.

## 1. Invariant and scope

In Alias29.U2752.LogHeap.Logical use

```lean
def HeadFrame (s t : MachineState) : Prop :=
  ∀ q : Word, 0xb1000 ≤ q.toNat → q.toNat + 8 ≤ 0xc0000 →
    q.toNat % 8 = 0 → t.getMem q = s.getMem q

theorem HeadFrame.saved {s t : MachineState} (p : HeadFrame s t) :
    t.getMem 0xb2000 = s.getMem 0xb2000 ∧
    t.getMem 0xb2008 = s.getMem 0xb2008 ∧
    t.getMem 0xb2010 = s.getMem 0xb2010
```

The three aligned addresses lie in the gap between the largest
possible frame array and the first record array. The stronger
interval statement is closed under concatenation by transitivity
at each q. Equality of the memory fields implies it immediately.

A code range alone gives no separation for a register-relative
store. For example the row write at frame offset 24 would address
0xb2000 with base 0xb1fe8. The missing premise is the realized
frame pointer. Likewise one must bound the indirect bucket link.
The rule proofs already have both bounds. Prefix and TracePrefix
provide no such bounds by themselves. The theorem below supplies
a framed witness of the rule, including its actual length. It
does not quantify over arbitrary runs starting at a search PC.

## 2. Export one fact before erasing each machine witness

Add a variant ending in _head to each machine rule. Insert HeadFrame s t
under the existing existential and retain the other results on the
very same t. Each original rule projects away this field, so older
callers keep their original signatures. The following are all the memory arguments.

* The two branches of join_regs have ch.mem. Compose that equality
  with kp.mem from visit in seek_rule_regs. The tip dispatch ends
  at visit. The Full jump only changes the PC. The six-step resume
  also has kp.mem, both in resume_row and in det_root_resume_step.
* RowAt.run_det already proves keep at every q other than
  addr H.active + 24. In RootAt.run the advance has keep with
  stateAddr s, rewritten by sa. The hit has the same keep after
  aligning the cursor write. Use one lemma in all three places.
  By frame_off the exceptional address has natural value
  0x92000 + 64 * H.active + 24. Since H.active < count l ≤ 1984,
  this is below 0xb1000.
* For MatchAt.run use MatchAt.keepAt on st. For det_tip_step use
  TipAt.keepAt on ex. The active frame base is below the gap by
  addr_lt. By list_span the active array starts at or above
  0xc0000. Thus q is below the new slot and below every possible
  old twin flag at offset 24. No twin case split is needed.
* In MatchAt.run_root, e.st gives the same bound for the first
  part. For the final store e.lay.dlo places d at least 28 above
  the active array base. Hence q+8 ≤ d in natural addresses and
  e.kd' applies with the alignment from HeadFrame. In run_miss
  the returned keep only needs the gap below the new slot,
  which follows from slotN and list_span. The weaker lower bound
  lists_ge_frames alone would allow overlap with the saved words.

## 3. Keep the existing deterministic system available

In Logical.Traverse introduce the strengthened step

```lean
def HeadDet (l : Layer) (I : Inputs) (h : Hash) (Offer : Heap → MachineState → Prop)
    (Inv : Heap → Ledger → Prop) (c : Config) (s : MachineState) : Prop :=
  lex3 (rank l) (succ l I h c) c ∧
    ∃ t k, RealS l I Offer Inv (succ l I h c) t ∧
      Prefix SignerLog.image h (SignerLog.Scan.TargetStages.stop l) s t k ∧
      TracePrefix h (SignerLog.Scan.TargetStages.stop l) s t k (queries l I h c) ∧
      HeadFrame s t ∧ k + c.L.steps ≤ (succ l I h c).L.steps

theorem head_step (B : Books l Inv) (offer : ∀ H t, RootHit l I H t → Offer H t)
    (c : Config) (s : MachineState) (r : RealS l I Offer Inv c s)
    (nd : c.phase ≠ .stopped) : HeadDet l I h Offer Inv c s
```

Use the existing seven deterministic proofs and dispatch once.
Erase the frame before detPhases.rule, preserving Det, detPhases,
search_det and search_pair. For the stronger run instead take
Real c t := RealS l I Offer Inv c t ∧ HeadFrame start t, with
all the other fields identical. Concatenate the frames inside
rule. DetPhases.run now yields the same first-stop result, and
induction on n identifies trail since next and calls agree.
Specializing Offer to RootHit and using stopped_out gives

```lean
theorem search_det_head (B : Books l Inv) (at0 : AtSeek l I H s)
    (inv : Inv H L) (sh : Shape l H none) :
    ∃ n t k, ((succ l I h)^[n] ⟨H,.seek,L⟩).phase = .stopped ∧
      (∀ m < n, ((succ l I h)^[m] ⟨H,.seek,L⟩).phase ≠ .stopped) ∧
      Outcome l I ((succ l I h)^[n] ⟨H,.seek,L⟩).H t ∧
      Inv ((succ l I h)^[n] ⟨H,.seek,L⟩).H ((succ l I h)^[n] ⟨H,.seek,L⟩).L ∧
      Prefix SignerLog.image h (SignerLog.Scan.TargetStages.stop l) s t k ∧
      TracePrefix h (SignerLog.Scan.TargetStages.stop l) s t k (trail l I h ⟨H,.seek,L⟩ n) ∧
      HeadFrame s t ∧ k + L.steps ≤ ((succ l I h)^[n] ⟨H,.seek,L⟩).L.steps
```

The initial estimate was 120–170 net lines for the strengthened proof.
The additive version uses 311 net lines including compatibility
statements and 43 axiom probes. All prior signatures are retained.
This reuses the local machine proofs without replaying any instruction.
The edits touch the rule modules on the traversal branch. The pure
heap, ledger, query list, cost and logical transition are unchanged.
