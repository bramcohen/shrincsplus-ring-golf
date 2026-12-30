# Paying the frame-5 continuation from frame 2

Against `bbbe65e752` on `bramcohen/opus-g1-rebind-stack`. The joint
bound for the walk and Low.phi is **3937993139** ordinary cycles.
The 190000000 continuation reserve and 90000000 launch bring it to
**4217993139**, leaving **70991913** below 4288985052. Only the frame-2
record term of HT3Walk.mu is needed. No strengthening of the
first-pass transition invariant is necessary.

## The two inequalities

In Alias29.U2752.SignerLog.HT3Walk, with variables as in
SignLogHT3WalkAll2752.price_le, prove

```lean
theorem price_keep_two (ag : ∀ j, 2 ≤ j → cur' j = cur j) :
    tipPrice 823 c + downPrice r 411 c st cur' + recLeft 7183 (c 2) ≤
      mu r p c st cur + walkStatic
```

Use price_le's proof unchanged up to its final omega. Its split_nodes
leaves the record sum over Ico 2 5 on the right. None of the tip or down
terms use it. Supply the following fact to that omega.

```lean
have saved : recLeft 7183 (c 2) ≤
    ∑ j ∈ Finset.Ico 2 5, recLeft (cap j) (c j) := by
  change recLeft (cap 2) (c 2) ≤ _
  exact Finset.single_le_sum (f := fun j => recLeft (cap j) (c j))
    (fun _ _ => Nat.zero_le _) (show 2 ∈ Finset.Ico 2 5 by decide)
```

In HT3Return.Low, open HT3 and HT3Walk. Place this beside phi_le in
SignLogHT3WalkHandoff2752 to see its private node_le or repeat that
two-line proof.

```lean
theorem phi_keep_two (z : FrameFive.Sizes) :
    phi z ≤ 2962081045 + recLeft 7183 z.k
```

Indeed for n = z.k ≤ 7183 the difference node 7183 0 − node 7183 n
is 8 tri n + 1500 n. This dominates recSum n = 7 tri n + 435 n.
For a Lean proof use

```lean
have h := z.two
have mono : tri z.k ≤ tri (2*7183) :=
  Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega))
have paid : node 7183 z.k + recSum z.k ≤ node 7183 0 := by
  have t0 : tri 0 = 0 := rfl
  unfold node
  rw [t0]
  change _ + (7 * tri z.k + 435 * z.k) ≤ _
  omega
```

Use the closed all-empty equality from phi_le and node_le for the
other three terms. Unfold phi to obtain
`phi z + recSum z.k ≤ 3145764721`. Now unfold recLeft and use
`have full : recSum 7183 = 183683676 := by decide` and omega.
This works also at both endpoints. The joint inequality at the
second-pass entry is thus

```lean
theorem joint_two {z : HT3.FrameFive.Sizes}
    (ag : ∀ j, 2 ≤ j → cur' j = cur j) (hk : z.k = c 2) :
    tipPrice 823 c + downPrice r 411 c st cur' + HT3Return.Low.phi z ≤
      mu r p c st cur + walkStatic + 2962081045 := by
  have a := price_keep_two (r := r) (p := p) (st := st) (c := c) ag
  have b := HT3Return.Low.phi_keep_two z
  rw [hk] at b
  omega
```

## Carrying the count without a new walk invariant

Use this refinement of Five in HT3Walk.

```lean
def FiveAt (b : Word) (r : MachineState) (M : Nat → Nat) (n : Nat)
    (t : MachineState) : Prop :=
  ∃ c' st' cur' q', JAt b r M (TopSeek.loc b 159) 5 c' st' cur' q' t ∧
    (c' 5 = cap 5 ∨ (cur' 5 = 0 ∧ c' 10 + c' 11 ≤ st' 5)) ∧ c' 2 = n
```

The exact two strengthened statements are

```lean
theorem JAt.down_two (code : CodeAt im b TopSeek.code)
    (tips : CodeAt im (TopSeek.loc b 65) TopHash.code)
    (twins : CodeAt im (TopSeek.loc b 65 + 308) TopTwins.code)
    (comb : HT3.Matched.Blocks im rb) (hloc : TopSeek.loc b 159 = TopCombine.loc rb 300)
    (hash : Hash) :
    ∀ d f (c st : Nat → Nat) (cur : Nat → Word) (q s : MachineState), f = 5 + d →
      JAt b r M b f c st cur q s →
      ∃ t c' st' cur' q' B O, FixedSegment im hash (Eq t) s B O ∧ B ≤ downBlocks f c ∧
        O ≤ downPrice r f c st cur ∧ JAt b r M (TopSeek.loc b 159) 5 c' st' cur' q' t ∧
        (c' 5 = cap 5 ∨ (cur' 5 = 0 ∧ c' 10 + c' 11 ≤ st' 5)) ∧ c' 2 = c 2

theorem Snap.toFive_two (seek : CodeAt im b TopSeek.code)
    (tips : CodeAt im (TopSeek.loc b 65) TopHash.code)
    (twins : CodeAt im (TopSeek.loc b 65 + 308) TopTwins.code)
    (batch : CodeAt im (TopSeek.loc b 159) TopBatch.code)
    (comb : HT3.Matched.Blocks im rb) (hloc : TopSeek.loc b 159 = TopCombine.loc rb 300)
    (hash : Hash) (h : Snap b r M 823 c st cur q s) (jo : JoinsOk r c st cur)
    (free : ¬ Written r 0xb2000) (rootReg : r.getReg .x6 = frame 1) (ports : TopHash.Ports r) :
    FixedSegment im hash (FiveAt b r M (c 2)) s (tipBlocks 823 c + downBlocks 411 c)
      (tipPrice 823 c + downPrice r 411 c st cur)
```

1. In SignLogHT3JoinFrame2752 clone JAt.down as JAt.down_two,
   appending `∧ c' 2 = c 2` after the parenthesized final disjunction.
   At d = 0 use `(same 2 (by omega)).1` from JAt.lazy. At a successor
   use `ihTwo.trans (same 2 (by omega)).1` with ihTwo from the recursive
   call and same from JAt.frame. Each processed frame is at least 5.
2. Clone SignLogHT3JoinRun2752.Snap.toFive with post
   `FiveAt b r M (c 2)`, same prices and arguments, including this
   changed post at Snap.tips. The final equality is
   `downTwo.trans (hc 2 (by omega))`, since tips preserve counts below
   412. This also works in JAt.down_writes and Snap.toFive_writes with
   their existing additional frame facts.
3. Refine First.handoff in SignLogHT3WalkHandoff2752 as follows.

```lean
theorem handoff_two {n : Nat} (a : First sk h r)
    (x5 : FiveAt 0x5a3c r Frames.modulus n t) :
    ∃ z, SignerLog.HT3Return.Low.Handoff t z ∧ z.k = n
```

   Destructure x5 once. Its count equality is the desired equality
   definitionally for the local z at line 113. Keep this existential
   coupled. Applying the old theorem after forgetting the equality
   would require an extra uniqueness argument.

## Binding the remaining work

A FixedSegment with already weakened price 975912094 loses the saving.
Bind the tail **inside start_end**. The continuation can demand the
stronger result post. In HT3Walk the exact generic interface is

```lean
def FinishTwo (im : Image) (hash : Hash) (b : Word) (r : MachineState)
    (M : Nat → Nat) (ra : Word) (post : MachineState → Prop) : Prop :=
  (∀ n t, FiveAt b r M n t →
    FixedSegment im hash post t 34700 (3152081045 + recLeft 7183 n)) ∧
  (∀ v t, TopCall.Returned v t ra 1 (TopCall.pair v) → post t)
```

For Low.done use handoff_two, Low.blocks_le and phi_keep_two to
weaken Handoff.tail, and ret.pc on the direct arm. For PackedTopBack
carry the needed entry, bank and choice facts on the same states
through these arms. The cost argument does not construct those facts.
If they require WalkWrites, insert it in each premise where consumed
and use the corresponding writes versions of the steps below.

With the existing start_end binders, add post and
`endings : FinishTwo im hash b r M ra post`. Replace the conclusion by

```lean
FixedSegment im hash post v (joinBlocks + beta c + 34700)
  (mu r p c st cur + walkStatic + 3152081045)
```

After Snap.of_start, use the refined Snap.toFive, blocks_le and
price_keep_two with exactly the existing composed cursor agreement.
Use `seg.bind (b' := 34700) (o' := 3152081045 + recLeft 7183 (c 2))
(endings.1 (c 2))`, then weaken by the two inequalities. The
continuation price here is constant across all endpoints of seg
because c is fixed *at the start of this second pass*.

With the walk_all binders and same extra arguments the conclusion is

```lean
FixedSegment im hash post s (beta c + (joinBlocks + 34700))
  ((walkSlack + 3152081045) + mu r p c st cur)
```

Invoke Inv.run_cont with K = walkSlack + 3152081045 and
B = joinBlocks + 34700. In both start_of_full and start_of_restart
use the refined start_end at the counts of the ExitR witness.
For RootOffer.selected finish by `.next (endings.2 v _ rt)`.
The old inequalities on n, the exit runs and walkSlack are unchanged.
At Inv.start use beta_le, joinBlocks_eq, walkSlack_eq and mu_le.

| Quantity | Bound |
|---|---:|
| Walk blocks including low | 59570 + 40160 + 34700 = 134430 |
| Walk ordinary including low | 277123004 + 698789090 + 3152081045 = 4127993139 |
| With launch_input, blocks | 380724 + 134430 = 515154 |
| With launch_input, ordinary | 89047877 + 4127993139 = 4217041016 |

In particular inside HT3.Launch.First the specialized target is

```lean
theorem walk_two (a : First sk h r) (post : MachineState → Prop)
    (endings : FinishTwo SignerLog.image h 0x5a3c r Frames.modulus 0x1010 post) :
    FixedSegment SignerLog.image h post r 134430 4127993139
```

Use the same code and layout inputs as First.walk. Bind directly to
SignLogHT3LaunchFixed2752.launch_input and weaken to 609051 and
4288985052. The old launch_bind fixes a larger ordinary budget.
With the rounded launch cost of 90000000 the opening claim follows.
