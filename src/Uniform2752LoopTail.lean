import Uniform2752Loop
import Uniform2754ImagesKeptProgram
import Uniform2754CallsCensus
import Uniform2752RetryAdapter
import HonestSaltProbability

/-! The 2,752 signing loop (`Uniform2752Loop`) as an instance of `SaltWire.fixed_event_le`
(`HonestSaltProbability`, PR 74): the probability that the loop gives up is at most `1/2^395`.

The route of PR 74 replaces the earlier `earlyMass` form of this module.  For the fixed-hash step
`step h := visitAt J m (start (h seed)) fuel h` (`Uniform2752Loop`) with the empty history it needs
the four things below.

* LOCALITY (`local_loop`): `SaltWire.LocalStep`: `step seen = step h` for every `seen` that agrees
  with `h` outside the message family and on the first `fuel - n` window entries `index s h i`.
  Proved here for the loop's own query: `msg (nonce (start (h seed)) fuel n) m` IS
  `index s h (fuel - 1 - n)` (`stream_index`, `hmsg`, and `nonce` as `start + (fuel-1-n)`), and
  `h seed` is outside the family.  The hypothesis `visitReads` names the addresses that
  `J.visit` may read: every message-family address in the footprint of `J.visit` at the attempt
  with `n` fuel left is `index s h i` for an index `i < fuel - n`: the CURRENT window entry and
  EARLIER ones are allowed, later ones are not.  (`J.select` reads no oracle.)  `step` is proved
  local directly, with `eval_on_footprint`, and not through `local_of_reads` (the step is not of
  the form `reading s body`: its base salt `start (h seed)` is part of the step).
* COVER: `bad` (about the program `p`) implies that the loop gives up under `h` (`bridge`), and
  `gaveUp_iff` turns that into `exhausted (step h) fuel slots [] (fun _ => ()) = true`.
* RATES (`AbsoluteRates`): on the carrier of `SaltWire.sampled`, the state is `(seen, history)`.
  The per-attempt bounds must hold for EVERY reachable `seen` with `Seen s h seen i` (so uniformly
  in the draws already revealed and in the history on the invariant), for every `h` with
  `eligible h`: skip mass at most `1 - 1/120000` and retry mass at most `1/10^10`.  This is the
  hypothesis the candidate search must meet.
* BRIDGE (the one remaining hypothesis, `bridge`): `bad (run of p under h)` implies `eligible
  (hide s h)` and that the loop gives up under `h`.  For a `Submission`'s sign run `p` this
  is the missing link between `s.run .sign` and the loop `Effect`.  Besides loop exhaustion the
  cover of `fixed_event_le` must then also handle faults and cutoffs: termination without a
  cutoff is `SignLoopTermination` (PR 67); a cutoff event is bounded by the `1/2^388` of
  `HonestSignCutoff.giveup_le` only if a cutoff exists.  Nothing here links `s` to a program.

`gives_up_le` instantiates `p` with the loop itself (after the seed query).

CAVEAT: `AbsoluteRates` is NOT satisfiable for every table.  Under a fixed outside hash the retry
mass at an empty history is not bounded by `1/10^10`: if a whole last row has no successful
stage-3 visit on the fixed table, every accepted hit there retries (`CallsCensus.last_mass` gives
at least `3.13e-8`).  Also `AbsoluteRates.next` is unindexed: `safe` with `fs.length < 26` is not
closed under the last retry, and `n`, `k` can be reused.  So `gives_up_le` stands as a theorem
whose hypothesis does not hold in general; nothing should be built on it.  The route that
supersedes it bounds the outside AVERAGE at each repaint conditional on past reads, with the exact
table `Uniform2752RetryH.H` and `Uniform2752RetryH.tail` (`2^25` attempts, 26 slots, `1/2^395`). -/
namespace Uniform2752.Loop
open ShrincsGolf RiscvZkvm.Rv64 OracleComp OracleComp.EvalDist Alias29.Contest Alias29.SignRetry
open Alias29.U2754.Images.Kept (RawDigest)
open Short2755.Primary.RootGame.Counter92 (Salt)
open Short2755.Primary.RootGame.Alias29.External.Projection (msg)
open scoped BigOperators
noncomputable section
set_option autoImplicit false
attribute [local irreducible] msg

/-- The two upper bounds of one frame: skip mass and retry mass, uniformly on the invariant. -/
structure AbsoluteRates {S A : Type} [Fintype A] (visit : Visit S A) (safe : S → Prop)
    (fuel slots : ℕ) : Prop where
  skip : ∀ n < fuel, ∀ k < slots, ∀ s, safe s →
    (𝔼 x, skipped (visit n k s x)) ≤ 1 - 1/120000
  retry : ∀ n < fuel, ∀ k < slots, ∀ s, safe s →
    (𝔼 x, retried (visit n k s x)) ≤ 1/10^10
  next : ∀ n < fuel, ∀ k < slots, ∀ s, safe s → ∀ x,
    match visit n k s x with
    | .issue => True
    | .skip t | .retry t => safe t

variable {Pl Out : Type}

theorem seed_not_message (s : MachineState) : SaltWire.seed s ∉ Set.range (SaltWire.message s) := by
  rintro ⟨r, e⟩
  exact SaltWire.seed_ne s r e

/-- The loop's own query is the window entry of the attempt with `n` fuel left. -/
theorem query_index (s : MachineState) (m : Message) {fuel : ℕ} (len : fuel ≤ 2^64)
    (hmsg : ∀ r, msg r m = SaltWire.message s r) (h : Hash) {n : ℕ} (hn : n < fuel) :
    msg (nonce (SaltWire.start (h (SaltWire.seed s))) fuel n) m =
      SaltWire.index s h (fuel - 1 - n) := by
  have st := SaltWire.stream_index len s (h (SaltWire.seed s)) ⟨fuel - 1 - n, by omega⟩
  rw [hmsg]
  unfold SaltWire.index
  exact st.symm

/-- The fixed-hash step of the loop. -/
def stepOf (J : Job Pl Out) (m : Message) (s : MachineState) (fuel : ℕ) (g : Hash) :
    Visit (History Pl) Unit :=
  visitAt J m (SaltWire.start (g (SaltWire.seed s))) fuel g

/-- `J.visit` reads, among the window addresses, only entries already revealed. -/
def VisitReads (J : Job Pl Out) (s : MachineState) (fuel : ℕ) (h : Hash) : Prop :=
  ∀ n < fuel, ∀ a pl,
    ∀ q ∈ footprint (liftM (J.visit (nonce (SaltWire.start (h (SaltWire.seed s))) fuel n) a pl) :
        OracleComp World _),
      q ∈ Set.range (SaltWire.message s) → ∃ i < fuel - n, q = SaltWire.index s h i

theorem local_loop (J : Job Pl Out) (m : Message) (s : MachineState) {fuel slots : ℕ}
    (len : fuel ≤ 2^64) (hmsg : ∀ r, msg r m = SaltWire.message s r) (h : Hash)
    (reads : VisitReads J s fuel h) :
    SaltWire.LocalStep s fuel slots (stepOf J m s fuel) h := by
  intro n hn k hk x seen ok
  have se : seen (SaltWire.seed s) = h (SaltWire.seed s) := ok.outside _ (seed_not_message s)
  have hq : seen (msg (nonce (SaltWire.start (h (SaltWire.seed s))) fuel n) m) =
      h (msg (nonce (SaltWire.start (h (SaltWire.seed s))) fuel n) m) := by
    rw [query_index s m len hmsg h hn]
    exact ok.prior (fuel - 1 - n) (by omega)
  have hv : ∀ a pl, evalWithAnswerFn seen
        (J.visit (nonce (SaltWire.start (h (SaltWire.seed s))) fuel n) a pl) =
      evalWithAnswerFn h (J.visit (nonce (SaltWire.start (h (SaltWire.seed s))) fuel n) a pl) := by
    intro a pl
    apply eval_on_footprint
    intro q hq'
    by_cases mem : q ∈ Set.range (SaltWire.message s)
    · obtain ⟨i, hi, rfl⟩ := reads n hn a pl q hq' mem
      exact ok.prior i hi
    · exact ok.outside q mem
  simp only [stepOf, visitAt, Uniform2752.Loop.step]
  rw [se, hq]
  simp only [hv]

/-- The retry tail of one frame on the carrier of `sampled`. -/
theorem paid_loop {fuel slots : ℕ} (hn : 2^25 ≤ fuel) (hk : 25 ≤ slots)
    {S : Type} (visit : Visit S (BitVec 256)) (safe : S → Prop) (start : S) (init : safe start)
    (r : AbsoluteRates visit safe fuel slots) :
    failure visit fuel slots start ≤ (1 : ℚ) / 2^395 :=
  failure_tail_of_absolute visit safe fuel slots r.skip r.retry r.next hn hk start init

/-- Any event `bad` of the program `p` whose occurrence makes the loop give up (`bridge`):
probability at most `1/2^395` at fuel `≥ 2^25` and `≥ 25` slots. -/
theorem event_le_loop {α : Type} (s : MachineState) (p : OracleComp HashSpec α) (bad : α → Prop)
    (J : Job Pl Out) (m : Message) {fuel slots : ℕ}
    (len : fuel ≤ 2^64) (hn : 2^25 ≤ fuel) (hk : 25 ≤ slots)
    (hmsg : ∀ r, msg r m = SaltWire.message s r)
    (eligible : Hash → Prop)
    (safe : Hash → Hash × History Pl → Prop)
    (init : ∀ h, eligible h → safe h (h, []))
    (rates : ∀ h, eligible h →
      AbsoluteRates (SaltWire.sampled s fuel (stepOf J m s fuel)) (safe h) fuel slots)
    (reads : ∀ h, eligible (SaltWire.hide s h) → VisitReads J s fuel h)
    (bridge : ∀ h : Hash, bad (evalWithAnswerFn h p) → eligible (SaltWire.hide s h) ∧
      (evalWithAnswerFn h (loop J m (SaltWire.start (h (SaltWire.seed s))) fuel slots fuel 0 [])).isNone
        = true) :
    Pr[bad | withRandomOracle p] ≤ ENNReal.ofReal (((1 : ℚ) / 2^395 : ℚ) : ℝ) := by
  refine SaltWire.fixed_event_le s p bad len eligible (stepOf J m s fuel) (fun _ => [])
    (by norm_num) (fun h hh => paid_loop hn hk _ (safe h) _ (init h hh) (rates h hh))
    (fun h hh => local_loop J m s len hmsg h (reads h hh)) ?_
  intro h hbad
  obtain ⟨hh, gave⟩ := bridge h hbad
  refine ⟨hh, ?_⟩
  have g := (gaveUp_iff J m (SaltWire.start (h (SaltWire.seed s))) fuel slots h fuel 0 []
    (Nat.zero_le _)).mp gave
  rw [Nat.sub_zero] at g
  exact g

/-- The loop itself, after the seed query: the probability that it gives up. -/
theorem gives_up_le (s : MachineState) (J : Job Pl Out) (m : Message) {fuel slots : ℕ}
    (len : fuel ≤ 2^64) (hn : 2^25 ≤ fuel) (hk : 25 ≤ slots)
    (hmsg : ∀ r, msg r m = SaltWire.message s r)
    (safe : Hash → Hash × History Pl → Prop)
    (init : ∀ h, safe h (h, []))
    (rates : ∀ h, AbsoluteRates (SaltWire.sampled s fuel (stepOf J m s fuel)) (safe h) fuel slots)
    (reads : ∀ h, VisitReads J s fuel h) :
    Pr[fun o : Option Out => o.isNone = true | withRandomOracle
        (hQuery (SaltWire.seed s) >>= fun a => loop J m (SaltWire.start a) fuel slots fuel 0 [])]
      ≤ ENNReal.ofReal (((1 : ℚ) / 2^395 : ℚ) : ℝ) :=
  event_le_loop s _ _ J m len hn hk hmsg (fun _ => True) safe (fun h _ => init h)
    (fun h _ => rates h) (fun h _ => reads h)
    (fun h hb => ⟨trivial, by rw [evalWithAnswerFn_bind] at hb; exact hb⟩)

#print axioms query_index
#print axioms local_loop
#print axioms event_le_loop
#print axioms gives_up_le
end
end Uniform2752.Loop
