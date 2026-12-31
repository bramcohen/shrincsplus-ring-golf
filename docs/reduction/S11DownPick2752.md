# Share the descending scan and the root scan

The retry states save different return addresses. Forcing the signer to
satisfy the keygen saved-link premise would demand equality of the distinct
words 0x1010 and 0x1020. Instead index both predicates by the saved word.
In Top2752ScanDown change DownAt and RootAt from (b : Word) to
(b ra : Word), replacing only the final constant of TopCall.Saved by ra.
In down_tip, DownAt.pre, JoinBatchOut.next, down_join, down_root and
down_run introduce implicit {ra : Word}, insert ra after b in each use of
both predicates, and replace the Saved constant in next. For instance

    theorem down_run {ra : Word} (c : HT3.Matched.Blocks im b) :
      ∀ n, 1 ≤ n → n + 1 < 824 → ∀ (m : MachineState) (H : Heap),
        DownAt b ra T A H (n + 1) m →
        SimRun im m (batchDown T n H) (downSteps n)
          (fun t H' cost => RootAt b ra T A H' t ∧ Fair cost ∧
            cost.blocks ≤ downBlocks n)

Carry ra fixed through recursion, explicitly in the partial recursive
application. At a tip, TipDone.preserved already quantifies over ra.
At a join, the saved control register follows from jo.regs and the saved
link from jo.mem via kept_link at 0xb2000. Neither proof inspects the
word stored there. At two frames remaining in the index convention
j=2, down_root finishes at frame 1. The one-step case adds zero cost
to this result. The successor binds a tip or join to the smaller run,
using Fair.add and the existing downSteps_succ and downBlocks_succ.
Keep both RetryAt.downAt and SignRetryAt.downAt at their actual PCs,
supplying ra=0x1020 and ra=0x1010 respectively. Both down clients use
this same induction. Retain sign_bind_flat for external consumers.

## Root

Insert ra in RootAt.input and RootAt.ready too. In ready the result
is HT3.Root.Ready t b ra (H 2).use.length (H 3).use.length.
Generalize root_pick as follows.

    theorem root_pick {im : Image} {b ra : Word}
        (code : TopBatch.BatchImage im b) (h : RootAt b ra T A H t) :
        SimRun im t (pure (rootPick H)) rootSteps (fun z o c =>
          TopCall.Terminal b z (o.map (KeygenTie.narrow ∘ scanFull.pair)) ∧
          TopCall.Saved z ra ∧ c.blocks = 0 ∧ Fair c)

RootIn uses child lists and the frame, independent of the link.
Use code in both TopBatch.combine_root and HT3.Root.offer. On a miss,
pairs_none identifies the result and the PC computation reassociates
b plus constant offsets with BitVec.add_assoc, giving b + 0x5e0.
The saved memory proof uses ready at ra. On a hit use pairs_head
with the first-row and first-column exclusions. Alignment and the two
child pointer reads use the same frame addresses. The offer theorem
already takes arbitrary im, b and ra. The chosen pair reads the same
two slots and meets the same rootSteps bound. At the two retry clients
pass TopBatch.keygen_batch or liveBlocks.batch, respectively. No
conversion between images, states or saved words is involved.

## Price

Run python3 -I -B docs/reduction/scripts/S11DownPick2752.py on the
frozen SignerBypass2752 directory with locals.tsv and residual.tsv.
Output SHA256 0681cfb55622ce8f513d373576781470d25badb55180b8dd1b8c2efd683199ef.
Both source comparisons pass modulo the explicit replacements and
comment/space normalization. All four files survive and have no terminal
or residual candidate. Drop every name-list token, comment and whitespace
byte from the signer fragments, debit every signer local shortening,
and charge no import, scope, bundle, print or file deletion. Reserve 1250 B
for descent parameters and call changes and 850 B for root parameters,
calls and scope. Keep the import paths even if the signer pick file
becomes a forwarding module. Root savings depend on descent. Elaboration
and timing remain open.

| Parent and key | Stage | Owner | Evidence | ΔμG | ΔB | Δs |
|---|---:|---|---|---:|---:|---:|
| 10.9.1 W17.DN | 3 | astra-w17 | S11DownPick2752 descent 4807−60−1250 | 0 | −3497 | 0 |
| 10.9.1 W17.RP | 3 | astra-w17 | S11DownPick2752 root after DN 3999−40−850 | 0 | −3109 | 0 |
