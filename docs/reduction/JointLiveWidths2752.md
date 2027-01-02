# RL-40. Enlarged stage couplings on the installed live class

The terminal proof of hcouple_4stages at 44d0f663f2 already calls
hfresh_w_concrete. The needed intermediate object for the installed
signer is FreshCut.StageData. A width inequality alone does not imply
its four component inequalities. Extract the four arguments of that
application directly from the same joint witnesses.

Define JointData on the parameters of StageData by retaining st, succ3
through succ0, scan and hstop, and replacing hstage0 through hstage3 by
a single JointStageCouplings jc at these same times and predicates.

```lean
def JointData.toStages
    (x : JointData s sk tree mark top m i j c q mk fs w)
    (select : ∀ g, transcript s sk tree mark top i (m,g) = c →
      liveAt s sk tree mark i (m,g) = some j →
      kindAt s sk tree mark i (m,g) = .fresh →
      widthAt s sk tree mark i (m,g) = w →
      Uniform2752.PhysSelect.kind mk fs (g q) = .fresh w) :
    StageData s sk tree mark top m i j c q mk fs w
```

At each of the three stopped transcripts use the corresponding finite
index instance from jc, partition, disjointness, carry and cost data and
both defect bounds in hstage0_of_joint_coupling through
hstage2_of_joint_coupling. For the outer stage use its global index and
select in hstage3_of_joint_coupling. All four outputs are on the original
table. No marginal claim about a success event conditional on a carry
is used.

Specialize LiveWidth with JointData in place of StageData, calling this
JointWidth. For a representative g live at level j on the installed top
and a scan coordinate q with the specified underlying query, prove

```lean
def liveWidth_of_joint
    (hl : (onTables sk tree0 mark0 m).live i g = some j)
    (hq : (q : Query) = scanQuery sub sk i ((m,g) : Sample D))
    (x : JointWidth sk (Top.root Top.scanFull sk) m tree0 mark0 i j g q w) :
    LiveWidth sk (Top.root Top.scanFull sk) m tree0 mark0 i j g q w
```

Use seedSeen_on_live on g. Every h in the same transcript class has
the same kap by view_iff_kap. Thus its scan query is q, and at a live h
the mark and history equal the class constants by cut_hmark and cut_hfs.
By membership of q the extended hash replies h q. Substitute these three
identities in kindAt_fresh_iff to obtain select.

Consequently JointEstimates, obtained by replacing LiveWidth in
LiveEstimates by JointWidth, maps into LiveEstimates pointwise. Keep
entry, step and shared unchanged. Apply table_laws via table_inputs_of_live
for the fresh stage and sign_price_of_live_estimates for the keyed price.
The supplied coupling record is a real hypothesis. A physical construction
of the stopped partitions, local costs, scan and stopping laws and defect
bounds remains necessary for an unconditional estimate.
