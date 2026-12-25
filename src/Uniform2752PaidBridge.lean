import Uniform2752GiveUpRun
import PaidSignPrefix

/-! Section 3.3. Corrected bridge: the paid loop of the candidate job, with the earlier salt answers
carried in the state.

`Uniform2752PaidBridge` had state `History` and the one draw `b`, so a visit could not see the
earlier answers it may read (`Refresh.Covers`, `RunCovers`: indices `i < N - n`). Here the state is
`St := History × (Fin N → BitVec 256)`: the history and the tape of answers so far (entries from
`N - n` on are junk and never read). A visit of `bridge2 .. y` puts the tape on the hidden outside
hash `y` (`overlay`), which is `Refresh.prefixHash` of the table, and runs `Loop.step` on it.
The start state does not depend on the table, so `Start` is trivial.
Proved: `visit_eq_attempt` (the replacement of `reads_current`, from `VisitReads` = the `family`
field of `Reach`/`RunReach`), `next_paid`, `next_counters`, `access2_start`, `PaidFacts2.moves`. -/
namespace Uniform2752.GiveUp
open ShrincsGolf OracleComp OracleComp.EvalDist RiscvZkvm.Rv64
open Alias29.Contest Alias29.Contest.SaltWire Alias29.SignRetry
open Uniform2754.Calls.Digest (Stage)
open Uniform2752.Loop (Job History nonce baseOf nonce_index Loaded)
open Short2755.Primary.RootGame.Alias29.External.Projection (msg)
open ShrincsGolfCandidate.Match
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
attribute [local irreducible] footprint seed message index stream msg

/-- The abstract charge of a visit, as in the first draft. -/
structure Tariff where
  fee : Digest.Place → BitVec 256 → Nat
  skip : Nat
  setup : Nat

def Tariff.charge (T : Tariff) (mark : Digest.Mark) (fs : History Digest.Place) (b : BitVec 256) :
    Nat :=
  match Digest.select mark fs b with
  | none => T.skip
  | some p => T.fee p b

/-- History of failed places and the tape of answers drawn so far. -/
abbrev St := History Digest.Place × (Fin (2^25) → BitVec 256)

/-- The hidden hash `y` with the first `2^25 - n` tape answers put at their salt queries.
Same as `Refresh.prefixHash`, with the outside hash given instead of the table. -/
def overlay (s : MachineState) (y : Hash) (n : ℕ) (w : Fin (2^25) → BitVec 256) : Hash :=
  fun q => if hi : ∃ i : Fin (2^25), i.val < 2^25 - n ∧ q = index s y i.val then w hi.choose
    else y q

/-- Keep the state on the successor of a decision. -/
def lift (w : Fin (2^25) → BitVec 256) : Decision (History Digest.Place) → Decision St
  | .issue => .issue
  | .skip t => .skip (t, w)
  | .retry t => .retry (t, w)

variable {Out : Type} {s : MachineState} {m : Message} {D : Finset Query} {mark : Digest.Mark}
  {visit : Salt → BitVec 256 → Digest.Place → OracleComp HashSpec (Stage ⊕ Out)}

/-- The paid loop at the hidden outside hash `y`. The visit at `(fs, w)` with draw `b` records `b`
at `pos n`, reads the overlay of `w`, and takes the decision of the real step. -/
def bridge2 (T : Tariff) (mark : Digest.Mark)
    (visit : Salt → BitVec 256 → Digest.Place → OracleComp HashSpec (Stage ⊕ Out))
    (m : Message) (s : MachineState) (y : Hash) : PaidLoop St (BitVec 256) where
  visit n _ st b :=
    lift (Function.update st.2 (Refresh.pos (2^25) n) b)
      (Uniform2752.Loop.step (job mark visit) m
        (baseOf s (overlay s y n (Function.update st.2 (Refresh.pos (2^25) n) b))) (2^25)
        (overlay s y n (Function.update st.2 (Refresh.pos (2^25) n) b)) n st.1)
  charge _ _ st b := T.charge mark st.1 b
  start := ([], fun _ => 0)
  setup := T.setup

def loopAt (T : Tariff) (mark : Digest.Mark)
    (visit : Salt → BitVec 256 → Digest.Place → OracleComp HashSpec (Stage ⊕ Out))
    (m : Message) (s : MachineState) (D : Finset Query) (g : D → BitVec 256) :
    PaidLoop St (BitVec 256) :=
  bridge2 T mark visit m s (hide s (extend D ∅ g))

theorem loopAt_eq (T : Tariff) :
    Alias29.U2752.PaidSign.tableLoop s D (bridge2 T mark visit m s) = loopAt T mark visit m s D :=
  rfl

/-! ### The overlay is what the visit may see -/

theorem overlay_eq (g : D → BitVec 256) (n : ℕ) (w : Fin (2^25) → BitVec 256) :
    overlay s (hide s (extend D ∅ g)) n w = Refresh.prefixHash s n (g, w) := by
  have hs : hide s (extend D ∅ g) (seed s) = extend D ∅ g (seed s) :=
    (hidden s (extend D ∅ g)).outside _ (Refresh.seed_out s)
  have hi : ∀ i, index s (hide s (extend D ∅ g)) i = index s (extend D ∅ g) i := by
    intro i; unfold index; rw [hs]
  funext q
  unfold overlay Refresh.prefixHash
  simp only [hi]

theorem overlay_visible (len : 2^25 ≤ 2^64) (g : D → BitVec 256) (n : ℕ)
    (w : Fin (2^25) → BitVec 256) :
    Refresh.Visible s n (g, w) (overlay s (hide s (extend D ∅ g)) n w) := by
  rw [overlay_eq]; exact Refresh.prefix_visible len s n (g, w)

/-- Two hashes that show the same environment through `n` agree as `LocalStep` asks. -/
theorem visible_seen {N n : ℕ} {x : Refresh.Env D N} {h h' : Hash}
    (hv : Refresh.Visible s n x h) (hv' : Refresh.Visible s n x h') : Seen s h h' (N - n) := by
  have ix : ∀ j, index s h j = index s (extend D ∅ x.1) j := by
    intro j; unfold index; rw [hv.outside _ (Refresh.seed_out s)]
  refine ⟨fun q hq => (hv'.outside q hq).trans (hv.outside q hq).symm, fun j hj => ?_⟩
  rw [ix j]
  exact (hv'.salt ⟨j, by omega⟩ hj).trans (hv.salt ⟨j, by omega⟩ hj).symm

/-- The current draw is the salt answer the step reads (as in `Visible.step`). -/
theorem visible_current {N n : ℕ} [NeZero N] {x : Refresh.Env D N} {h : Hash}
    (hv : Refresh.Visible s n x h) (loaded : Loaded s m) (len : N ≤ 2^64) (hn : n < N) :
    h (msg (nonce (baseOf s h) N n) m) = x.2 (Refresh.pos N n) := by
  have base : baseOf s h = baseOf s (extend D ∅ x.1) :=
    congrArg start (hv.outside _ (Refresh.seed_out s))
  rw [base, nonce_index loaded len _ n hn]
  exact hv.salt (Refresh.pos N n) (by simp only [Refresh.pos]; omega)

/-! ### The replacement of `reads_current` -/

/-- The paid visit at the tape `w = update tape (pos n) b` is the real attempt on the environment
`(g, w)`, with the tape kept in the state. It uses `family` (every visit reads only the answers
revealed so far, a field of `Reach` and `RunReach`) and no other fact. Entries of `w` from
`N - n` on are junk and do not matter. -/
theorem visit_eq_attempt (T : Tariff) (loaded : Loaded s m) (len : 2^25 ≤ 2^64)
    (family : ∀ h : Hash, Uniform2752.Loop.VisitReads (job mark visit) s (2^25) h)
    (g : D → BitVec 256) {n : ℕ} (k : ℕ) (hn : n < 2^25) (st : St) (b : BitVec 256) :
    (bridge2 T mark visit m s (hide s (extend D ∅ g))).visit n k st b =
      lift (Function.update st.2 (Refresh.pos (2^25) n) b)
        (RetryPrefix.attempt (job mark visit) m s D (2^25) n k st.1
          (g, Function.update st.2 (Refresh.pos (2^25) n) b)) := by
  set w := Function.update st.2 (Refresh.pos (2^25) n) b with hw
  have seen : Seen s (RetryPrefix.table s (g, w)) (overlay s (hide s (extend D ∅ g)) n w)
      (2^25 - n) :=
    visible_seen (s := s) (N := 2^25) (n := n) (x := (g, w))
      (h := RetryPrefix.table s (g, w)) (h' := overlay s (hide s (extend D ∅ g)) n w)
      (table_visible len n (g, w)) (overlay_visible len g n w)
  have hmsg : ∀ r, msg r m = SaltWire.message s r := fun r => Uniform2752.Loop.message_eq loaded r
  have loc := Uniform2752.Loop.local_loop (job mark visit) m s (slots := k+1) len hmsg
    (RetryPrefix.table s (g, w)) (family _)
  have := loc n hn k (Nat.lt_succ_self k) st.1 (overlay s (hide s (extend D ∅ g)) n w) seen
  exact congrArg (lift w) this

/-- A paid transition is a transition of the attempt, with the tape updated. -/
theorem next_lift {w : Fin (2^25) → BitVec 256} {d : Decision (History Digest.Place)} {k j : ℕ}
    {t' : St} (h : PaidLoop.Access.Next k (lift w d) j t') :
    ∃ t, t' = (t, w) ∧ RetryPrefix.Next k d j t := by
  cases d with
  | issue => cases h
  | skip t =>
    change PaidLoop.Access.Next k (.skip (t, w)) j t' at h
    cases h; exact ⟨t, rfl, .skip t⟩
  | retry t =>
    change PaidLoop.Access.Next k (.retry (t, w)) j t' at h
    cases h; exact ⟨t, rfl, .retry t⟩

/-! ### Transitions and counters -/

/-- Skip and retry are the two decisions of the step, on the draw `b`; the tape records `b`. -/
theorem next_paid (T : Tariff) (loaded : Loaded s m) (len : 2^25 ≤ 2^64)
    (family : ∀ h : Hash, Uniform2752.Loop.VisitReads (job mark visit) s (2^25) h)
    (g : D → BitVec 256) {n k : ℕ} (hn : n < 2^25) {st : St} {b : BitVec 256} {j : ℕ} {st' : St}
    (next : PaidLoop.Access.Next k ((loopAt T mark visit m s D g).visit n k st b) j st') :
    st'.2 = Function.update st.2 (Refresh.pos (2^25) n) b ∧
    ((j = k + 1 ∧ st'.1 = st.1 ∧ Digest.select mark st.1 b = none) ∨
     (j = k ∧ ∃ p stg, Digest.select mark st.1 b = some p ∧ st'.1 = (p, stg) :: st.1)) := by
  have next' : PaidLoop.Access.Next k (lift (Function.update st.2 (Refresh.pos (2^25) n) b)
      (RetryPrefix.attempt (job mark visit) m s D (2^25) n k st.1
        (g, Function.update st.2 (Refresh.pos (2^25) n) b))) j st' := by
    rw [← visit_eq_attempt T loaded len family g k hn st b]; exact next
  obtain ⟨t, rfl, nx⟩ := next_lift next'
  refine ⟨rfl, ?_⟩
  have cur : (Function.update st.2 (Refresh.pos (2^25) n) b) (Refresh.pos (2^25) n) = b :=
    Function.update_self _ _ _
  have := next_cases (s := s) (m := m) (mark := mark) (visit := visit) loaded len hn
    (g, Function.update st.2 (Refresh.pos (2^25) n) b) st.1 k j t nx
  simpa only [cur] using this

theorem next_counters (T : Tariff) (loaded : Loaded s m) (len : 2^25 ≤ 2^64)
    (family : ∀ h : Hash, Uniform2752.Loop.VisitReads (job mark visit) s (2^25) h)
    (g : D → BitVec 256) {n k : ℕ} (hn : n < 2^25) {st : St} {b : BitVec 256} {j : ℕ} {st' : St}
    (next : PaidLoop.Access.Next k ((loopAt T mark visit m s D g).visit n k st b) j st') :
    st'.1.length + j = st.1.length + k + 1 := by
  rcases (next_paid T loaded len family g hn next).2 with ⟨hj, hg, _⟩ | ⟨hj, p, stg, _, hg⟩
  · subst hj; rw [hg]; omega
  · subst hj; rw [hg]; simp only [List.length_cons]; omega

/-! ### Access from the run job -/

/-- Readiness and freedom of the run job, read at the tape in the state. The counters are bounded
here because `Moves` needs `n < 2^25` and `k < 26`. -/
def access2 (cj : RunJob s m D mark visit) : PaidLoop.Access St (D → BitVec 256) where
  ready n k st g := n ≤ 2^25 ∧ k ≤ 26 ∧ cj.ready n k st.1 (g, st.2)
  free n _ st g g' := Refresh.Free (cj.locked st.1) n (g, st.2) (g', st.2)

theorem access2_start (cj : RunJob s m D mark visit) (T : Tariff)
    (ready_start : ∀ x, cj.ready (2^25) 26 [] x) :
    (access2 cj).Start (loopAt T mark visit m s D) (2^25) 26 := by
  intro g
  refine ⟨⟨Nat.le_refl _, Nat.le_refl _, ready_start _⟩, ?_⟩
  intro a b
  constructor
  · simp only [loopAt, bridge2]
  · simp only [loopAt, bridge2]

/-- What nothing in the repository gives. `V` is the continuation value of the prefix evidence. -/
structure PaidFacts2 (cj : RunJob s m D mark visit) (T : Tariff) (V : ℕ → ℕ → St → ℝ) : Prop where
  /-- readiness ignores tape entries not yet drawn (`rfl` for the candidate's invariant) -/
  ready_tape : ∀ n k fs (g : D → BitVec 256) (w w' : Fin (2^25) → BitVec 256),
    (∀ i : Fin (2^25), i.val < 2^25 - n → w i = w' i) → cj.ready n k fs (g, w) →
      cj.ready n k fs (g, w')
  /-- the empty suffix has unit price (no attempts left) -/
  empty : ∀ k st (g : D → BitVec 256), (access2 cj).ready 0 k st g → 1 ≤ V 0 k st
  /-- the empty suffix has unit price (no slots left) -/
  stop : ∀ n st (g : D → BitVec 256), (access2 cj).ready n 0 st g → 1 ≤ V n 0 st
  /-- the one-visit price, averaged over the tables of an admissible prefix, fits the next value -/
  paid : (access2 cj).Paid (loopAt T mark visit m s D) V

#print axioms visit_eq_attempt
#print axioms next_paid
#print axioms next_counters
#print axioms access2_start
namespace PaidFacts2
variable {cj : RunJob s m D mark visit} {T : Tariff} {V : ℕ → ℕ → St → ℝ}

theorem moves (F : PaidFacts2 cj T V) (loaded : Loaded s m) (len : 2^25 ≤ 2^64)
    (family : ∀ h : Hash, Uniform2752.Loop.VisitReads (job mark visit) s (2^25) h) :
    (access2 cj).Moves (loopAt T mark visit m s D) := by
  intro n k st g ⟨hn, hk, hr⟩ b l t next
  generalize hw : Function.update st.2 (Refresh.pos (2^25) n) b = w
  have agree : ∀ i : Fin (2^25), i.val < 2^25 - (n+1) → st.2 i = w i := by
    intro i hi
    rw [← hw]
    exact (Function.update_of_ne (fun e => by simp [Refresh.pos, e] at hi) _ _).symm
  have hr' : cj.ready (n+1) (k+1) st.1 (g, w) := F.ready_tape _ _ _ g _ _ agree hr
  have next' : PaidLoop.Access.Next k (lift w (RetryPrefix.attempt (job mark visit) m s D (2^25)
      n k st.1 (g, w))) l t := by
    rw [← hw, ← visit_eq_attempt T loaded len family g k (by omega) st b]; exact next
  obtain ⟨t', rfl, nx⟩ := next_lift next'
  have hl : l ≤ 26 := by
    rcases next_cases (s := s) (m := m) (mark := mark) (visit := visit) loaded len (n := n) (by omega) (g, w) st.1 k l t' nx with
      ⟨e, _⟩ | ⟨e, _⟩ <;> omega
  have mv := moves_run cj loaded n (by omega) k (by omega) st.1 (g, w) hr' l t' nx
  refine ⟨⟨by omega, hl, mv.1⟩, fun g' hf => ?_⟩
  obtain ⟨fr, same⟩ := mv.2 (g', w) hf
  refine ⟨⟨fr.outside, fun _ _ => rfl⟩, ?_, rfl⟩
  change (bridge2 T mark visit m s (hide s (extend D ∅ g'))).visit n k st b =
    (bridge2 T mark visit m s (hide s (extend D ∅ g))).visit n k st b
  rw [visit_eq_attempt T loaded len family g' k (by omega), visit_eq_attempt T loaded len family g
    k (by omega), hw]
  exact congrArg (lift w) same

/-- The `valid` field of `PrefixEvidence`, at `loop m := bridge2 T mark visit m u`. -/
theorem bound (F : PaidFacts2 cj T V) (loaded : Loaded s m) (len : 2^25 ≤ 2^64)
    (family : ∀ h : Hash, Uniform2752.Loop.VisitReads (job mark visit) s (2^25) h) :
    (access2 cj).Bound (loopAt T mark visit m s D) V :=
  ⟨F.empty, F.stop, F.moves loaded len family, F.paid⟩

end PaidFacts2

#print axioms visit_eq_attempt
#print axioms next_paid
#print axioms next_counters
#print axioms access2_start
#print axioms PaidFacts2.moves
end
end Uniform2752.GiveUp
