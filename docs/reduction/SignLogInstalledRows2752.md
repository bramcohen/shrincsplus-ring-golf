# A5r from the installed stage at a fixed exterior

Work in Alias29.U2752.InstalledRows. Use TargetStages.S and visit,
SignerLog.sub, LogRows.R (the version excluding key words), and
LogRows.Orders. The unqualified Covers below is LogCapTail.Covers.
Here is the deterministic interface and the remaining hypothesis.
The latter is shared machine work. This reduction by itself does
not discharge the four actual machine instances.

```lean
def raw {D : Finset Query} {i : Fin 4} {p : Digest.Place}
    (u : D → Ans) (v : LogRows.R D i.val p → Ans) : Hash :=
  extend D ∅ ((LogRows.place (LogRows.R D i.val p)).install u v)

def Works {D : Finset Query} {i : Fin 4} {p : Digest.Place}
    (h : Header D i p (digit p i) (upperDigits p i))
    (u : D → Ans) (F : Stages ℕ Unit) : Prop :=
  let Z := (drawSplit h.draw).N → Ans
  ∃ (carry : Z → Fin (newCT i.val)) (root : Z → Root) (ovf : Z → Prop),
    CapEvents i root ovf ∧
    ∀ v : LogRows.R D i.val p → Ans,
      let z := ((drawSplit h.draw).equiv v).1
      let g := raw (i := i) (p := p) u v
      (root z).Good i → ¬ ovf z →
      lost (strictHit (carry z)) (matchOffer (carry z))
        (fun j => g (packet i.val (digit p i) (upperDigits p i) (payload j)))
        ((root z).order i) 14 = false →
      ¬ LogRows.localFailure i p F g (extend D ∅ u)

def Installed (sk : SecretKey) (m : Message) : Prop :=
  ∀ (D : Finset Query), LogCapTail.Covers D →
    ∀ (one : ∀ q : Query, q.1 = 0 → q ∈ D)
      (u : D → Ans) (pair : Node × Node),
    evalWithAnswerFn (extend D ∅ u) (Top.root Top.scanFull sk) = some pair →
    ∀ (sa : Salt) (a : BitVec 256) (p : Digest.Place),
    Digest.pick (Signer.TopTokens.mark pair) a = some p →
    ∀ i : Fin 4, LogRows.Reached i p (S sk m sa a) (extend D ∅ u) →
      Works (header (p := p) (i := i) (fun _ => one _ rfl)) u (S sk m sa a)

theorem rows2752 (work : ∀ sk m, Installed sk m) :
    ∀ sk m μ, LogCapTail.HasCappedRows sub visit S sk m μ
```

## Exterior and transfer

Enlarge D by union with TargetStages.tableBound N for N at least
2^64. The existing rateDomain_covers and rateDomain_one supply both
coverage and all one-block packets. Keep this one domain throughout.
If another supplier requires an additional fixed finite book, first
adjoin it to D.

Take the first field directly at i,j,fs,x. Write n = remFuel i and
u for the required locked paint. Every key word present in the table
lies in C, hence in lockedRun. Paint preserves x.1 on it. Outside
the table both extensions use the same default. By marked_words and
eval_on_footprint, the good component of ReadyCap holds on u.
By marked_pair obtain a pair on extend D ∅ u with exactly mark μ.
By selectPhys_some, selection gives Digest.pick at that mark.
Every raw replacement has this same root pair by qall_root_layer
and word_scan, since extend_out applies to every key word. No
assumption that μ is globally attainable is needed.

Fix the salt from u, the updated message tape and the eligible row k.
The salt does not change under installation by noSeedR and extend_out.
For each v, prefix_visible.outside gives equality with raw u v at every
nonmessage coordinate. Thus Header.off gives equality on all judge
packets, and off_agree with visit_off gives equality of the entire
visit result. By compose and Stages.compose_eval, a failedAt witness
is a stage st with idx st = k.val and F.outcome (raw u v) p = inl st
for F = S sk m sa a. No restriction is made on w or v.

Use earlier_of_replay with logReplay on this very domain at the
original exterior extend D ∅ u. Its Earlier.prior applies because
extend_out holds on every query outside the row. Thus each such
failure gives both Reached at the exterior and localFailure with
the actual raw stage and the exterior carry by Prior.reached and
Prior.failure. If Reached is false, cap_vacuous applies since the
event is empty for every v. Otherwise take Works exactly once,
before choosing v. For good, nonoverflowing z, failure implies
lost = true by the displayed implication and Boolean cases.
Transport the judge vector by the packet equalities above.

This constructs CapPriced with oldShort = not Good, overflow = ovf,
extra shortage = length of order below Ncap, and the actual order.
Use Root.unique, Root.minimum and the three CapEvents inequalities.
CapPriced.pass supplies CappedFirstPass at exactly the requested
installation. The argument works even without using eligibility or
the numeric activity bounds. The good and selection premises are
still needed. There is no first-pass premise about history left.

## The machine obligation

Use the stopped child lists, never a zero-padded square. In the
RootModel route take rootOf and ovfOf on the same nondraw component.
The relevant event constructors are capEvents_owner, capEvents_ht0
and capEvents_ht12. To apply the paused induction of ReaderIssuePaused
§4, take U = length of Root.order, not a fixed old prefix. Since order
is a take, U is at most the installed counter. Good gives the old
minimum, even if the longer list is short. The identity payload_pack
and DirectRows.refusal with listSeries and Root.unique turn false lost
into false exhausted on exactly the installed offers. At consumption
t the saved cursor has U-t offers left in this prefix and the physical
counter has at least U-t. False exhaustion forces a next offer and a
positive retry allowance. A skip reduces only the former, a retry
both, and issue ends the argument even on the last element. A
shorter-than-cap stopped list therefore needs no continuation past
its end. Charge shortage of the extra offers separately by CapEvents.

At an upper row the conclusion must rule out failure of the selected
stage with the *incoming* operand from the exterior. At owner it must
rule out none on this installed evaluation. The reader statement
about a completed zero or an isolated owner computation alone does
not imply that the restricted stage reaches a successful endpoint
within its fuel. The installed simulation needs the input agreement,
permitted queries, finite traversal and return bound as well. The
stronger shared induction can project to the old prefix for R2–R3.
