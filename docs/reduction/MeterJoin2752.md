# Derive the tight recovery join from its metered proof

On the cap wire at d52a3b2e2 in Alias29.U2752.Top.Mem the old
Meter.ExactCost alone does **not** imply Fair. A cost with one
step, one block and 148 cycles satisfies the equation but exceeds
4 + 130. This is a counterexample to implication on records, without
any claim that a machine produces the record.

Replace the predicate in Meter by

~~~lean
def ExactCost (c : ExecCost) : Prop :=
  c.cycles = c.steps + 147*c.blocks ∧ 6*c.blocks ≤ c.steps
~~~

Straight pieces have zero blocks. Each pair has one block and
43+k steps and each tip has one block and 62 steps plus straight
pieces. Their cycle counts are respectively 190+k and 209 plus
the same straight costs. Hence every constructor supplies the
extra bound and both clauses add componentwise. At the two exits
that need only the equation project the first clause.

~~~lean
theorem Meter.ExactCost.fair {c : ExecCost} (h : Meter.ExactCost c) :
    Fair c

theorem meter_join_le (P : Nat) : Meter.joinSteps2 P ≤ joinSteps2 P

variable {im : Image} {b : Word} {T : Leaves} {P : Nat} {H : Heap}
theorem join_batch2 (c : HT3.Matched.Blocks im b) (hP : 2 ≤ P) (hP2 : P < 412)
    {s : MachineState} (h : JoinPre b T P H s) :
    SimRun im s (batchNode T P H) (joinSteps2 P)
      (fun u H' cost => (JoinBatchOut b T P s u H' cost ∧
        cost.blocks ≤ 2 * HT3.Frames.capacity P) ∧ Completed H P H')
~~~

Three times the step count covers 18 times the blocks, hence also
the missing 17 per block. This proves Fair including its second
clause. For the allowance comparison let X be the sum of the two
child capacities, C the local capAt, A = C + X. The common suffix
cancels. The old completion budget exceeds the metered one by

    (2*A+3)*(100+8*X+7*C) − ((A+1)*(200+4*X+7*C)+100)
      = (A+1)*(12*X+7*C)+8*X+7*C.

Use the additive identity before subtraction. Apply SimRun.conseq
to Meter.join_batch2 with this bound. Copy the program counter,
frame, mode, environment, finished frame, register preservation,
memory preservation, block bound and completion evidence directly.
Only the cost field needs the first theorem.

Keep hitB available to the metered use proof. The only external
use of the old use_tight is the replaced join proof in the frozen
scope. This change requires both metered and unmetered consumers
and no extra reachability from importing the meter. Recheck all
consumers before taking any saving.
