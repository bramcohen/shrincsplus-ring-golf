# RL-46. Shared replay with physical endpoint conditions

In Alias29.U2752.LogCap.Price.FreshCut define ReachedTail by modifying
TailEstimates sk m tree0 mark0 i j c s Y as follows. Use N = last + 1,
v = nextValAt quotes15 j and Yout = 1. Keep Next, A, f, their nonnegative
bounds, the two conditional moment inequalities and the Chain.back bound.
Replace the failure value premise by the following condition at a reached
failure of stage n with j.val = 14. Its endpoint at e (n+1) g is not
readyOf sub sk tree mark (m,g) at i+1 and unchanged count j.val.
Replace the final value premise by Typed at e N g on reach N.

```lean
theorem tail_of_reached (i : ℕ) (j : Level) (c : K D) (s : Fin 3) (Y : ℝ)
    (x : ReachedTail sk m tree0 mark0 i j c s Y) :
    TailEstimates sk m tree0 mark0 i j c s Y
```

For a reached failure the prior passes and initial liveness give quietC
strictly before the endpoint. At a nonfinal level use
shared_successor_value_le, whose last-level clause is then vacuous.
At the final level either the endpoint is out of fuel, has exited, or
is open. In the last case FailC forces readyC. By readyC_iff this is
a Cut at one of two counts. The unchanged Ready case is excluded by
hypothesis. The increased Ready case would force 15 < 15 by Ready.active.
Either remaining Cut disjunct gives PC 0x136c. These three alternatives
and quietC give shared_successor_value_le_at_stop.

For a run reaching N, use its last pass to obtain openness and the fuel
bound, and quietC with all earlier passes to exclude both kinds of Ready
before the endpoint. Apply shared_owner_output_unit with Typed. The
remaining charge difference is zero and there is no next live value,
so the terminal factor is exactly one.

At each live class and stratum take Y = sharedSlope j s * sharedWidthCap
+ sharedOffset j s. Apply SharedInputs.ofSheet to tail_of_reached and
replay_on_tables through the existing shared_on_tables proof, which invokes
hshared_s_prefix_price on precisely this class. This yields Replay given
termination, signing coverage, the two live call gaps and the reached
tail data, independently of the fresh width inputs. It remains necessary
to supply the physical stage schedule, its pass and failure moments,
backward scalar bound and both endpoint conditions. No assumption that
a shared failure always rejects is made.
