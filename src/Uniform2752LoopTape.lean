import Uniform2752LoopTail
import SignRetrySimulation
import SignStartupGuard

/-! Section 3.2. Identify the message query from the loader and compute a
sampled step on the fresh answer. For any fixed hash, `sign_failure_gaveUp`
connects a failed sign run to loop exhaustion using the path simulation
and checked costs alone. The separate `sign_failure_le` also requires a
uniform retry bound that fails on some candidate tables. -/

namespace Uniform2752.Loop
open ShrincsGolf ShrincsGolf.Riscv OracleComp OracleComp.EvalDist RiscvZkvm.Rv64
open Alias29.Contest Alias29.Contest.SaltWire Alias29.SignRetry
open Alias29.U2752.SignLoop Alias29.Images.StartupGuard
open Short2755.Primary.RootGame.Alias29.External.Projection (msg)
noncomputable section
set_option autoImplicit false

variable {Pl Out : Type} {s : MachineState} {m : Message} {top : ℕ}

/-- Only the four message words are needed to align the two formats. -/
def Loaded (s : MachineState) (m : Message) : Prop :=
  ∀ i < 4, s.getMem (BitVec.ofNat 64 (48+8*i)) = m.extractLsb' (64*i) 64

theorem message_eq (loaded : Loaded s m) (r : Salt) :
    msg r m = message s r := by
  unfold msg message block
  have m0 : s.getMem 48 = m.extractLsb' 0 64 := loaded 0 (by decide)
  have m1 : s.getMem 56 = m.extractLsb' 64 64 := loaded 1 (by decide)
  have m2 : s.getMem 64 = m.extractLsb' 128 64 := loaded 2 (by decide)
  have m3 : s.getMem 72 = m.extractLsb' 192 64 := loaded 3 (by decide)
  simp only [m0, m1, m2, m3]
  refine congrArg (ShrincsGolfCandidate.S2795.Wire.mkQuery 1 _) ?_
  funext i
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | _+7 => rfl

attribute [local irreducible] msg message seed index footprint

def baseOf (s : MachineState) (h : Hash) := start (h (seed s))

private theorem baseOf_def (s : MachineState) (h : Hash) : baseOf s h = start (h (seed s)) := rfl

theorem nonce_index (loaded : Loaded s m) (len : top ≤ 2^64)
    (h : Hash) (n : ℕ) (hn : n < top) :
    msg (nonce (baseOf s h) top n) m = index s h (top - (n+1)) := by
  rw [show top - (n+1) = top - 1 - n by omega]
  exact query_index s m len (message_eq loaded) h hn

variable (J : Job Pl Out)

/-- The fresh draw is exactly the input to the selector. A selected
visit still evaluates with the updated hash, including that answer. -/
theorem sampled_visit (loaded : Loaded s m) (len : top ≤ 2^64)
    (n : ℕ) (hn : n < top) (k : ℕ) (h : Hash) (fs : History Pl) (a : BitVec 256) :
    sampled s top (stepOf J m s top) n k (h,fs) a =
      let next := reveal s h (top - (n+1)) a
      match J.select fs a with
      | none => .skip (next,fs)
      | some place =>
        match evalWithAnswerFn next (J.visit (nonce (baseOf s h) top n) a place) with
        | .inl stage => .retry (next,(place,stage) :: fs)
        | .inr _ => .issue := by
  let next := reveal s h (top - (n+1)) a
  have ne : seed s ≠ index s h (top - (n+1)) := by
    rw [← nonce_index loaded len h n hn, message_eq loaded]
    exact (seed_ne s _).symm
  have same : baseOf s next = baseOf s h := congrArg start (reveal_other a ne)
  have here : next (msg (nonce (baseOf s h) top n) m) = a := by
    rw [nonce_index loaded len h n hn]
    exact reveal_here _ _ _ _
  simp only [sampled, stepOf, visitAt, step, ← baseOf_def]
  rw [show reveal s h (top - (n+1)) a = next from rfl, same, here]
  cases J.select fs a with
  | none => rfl
  | some place =>
    simp only []
    cases evalWithAnswerFn next (J.visit (nonce (baseOf s h) top n) a place) <;> rfl

section
variable {sub : Submission} {p : Plan} {r : Registers} {fuel slots : ℕ}
  (sk : SecretKey) (msgIn : Message)
local notation "entry" => (initialState sub Program.sign (sk,msgIn))

/-- A key event whose footprint avoids this message family keeps its
value when we hide all those answers before sampling. -/
theorem hide_key (s : MachineState) (lost : OracleComp HashSpec Bool)
    (sep : ∀ q ∈ footprint (liftM lost : OracleComp World Bool), q ∉ Set.range (message s))
    (h : Hash) : evalWithAnswerFn (hide s h) lost = evalWithAnswerFn h lost :=
  eval_on_footprint lost (fun q hq => (hidden s h).outside q (sep q hq))

/-- A failed sign run forces the loop to give up under this same hash.
This implication uses no assumptions about the distribution of retries. -/
theorem sign_failure_gaveUp (h : Hash)
    (sim : Machine.Simulates (sub.image .sign) h r fuel slots
      (stepOf J msgIn entry fuel h) [] entry)
    (paid : Checked sub p r fuel slots) (fits : slots < 2^64)
    (room : p.cycles fuel slots < CYCLE_LIMIT)
    (failed : (evalWithAnswerFn h (sub.run .sign (sk,msgIn))).output = none) :
    (evalWithAnswerFn h (loop J msgIn (baseOf entry h) fuel slots fuel 0 [])).isNone = true :=
  (gaveUp_iff J msgIn (baseOf entry h) fuel slots h fuel 0 [] (Nat.zero_le _)).mpr
    (sim.exhausted_of_none fits (paid.not_unfinished fits room h (sk,msgIn)) failed)

/-- Conditional per-message tail outside the key event. This requires
`AbsoluteRates` on every eligible hidden table. Some fixed tables violate
the retry cap, so this corollary does not establish the candidate bound. -/
theorem sign_failure_le
    (key : sub.layout.secretKey = 0) (addr : sub.layout.message = 48)
    (valid : LayoutValid sub.layout sub.sizes (sub.image .sign))
    (small : (sub.image .sign).byteSize < MAX_PROGRAM_BYTES)
    (lost : OracleComp HashSpec Bool)
    (sep : ∀ q ∈ footprint (liftM lost : OracleComp World Bool), q ∉ Set.range (message entry))
    (sim : ∀ h : Hash, evalWithAnswerFn h lost = false →
      Machine.Simulates (sub.image .sign) h r fuel slots
        (stepOf J msgIn entry fuel h) [] entry)
    (paid : Checked sub p r fuel slots) (room : p.cycles fuel slots < CYCLE_LIMIT)
    (len : fuel ≤ 2^64) (fits : slots < 2^64) (hn : 2^25 ≤ fuel) (hk : 25 ≤ slots)
    (reads : ∀ h, evalWithAnswerFn h lost = false → VisitReads J entry fuel h)
    (safe : Hash → Hash × History Pl → Prop)
    (init : ∀ h, evalWithAnswerFn h lost = false → safe (hide entry h) (hide entry h, []))
    (rates : ∀ h, evalWithAnswerFn h lost = false →
      AbsoluteRates (sampled entry fuel (stepOf J msgIn entry fuel))
        (safe (hide entry h)) fuel slots) :
    Pr[fun a => a.1 = false ∧ a.2.output = none |
      withRandomOracle (withKeyEvent lost (sub.run .sign (sk,msgIn)))] ≤
      (1 : ENNReal) / 2^395 := by
  have load : Loaded entry msgIn := (initial_inputs sub sk msgIn key addr valid small).message
  let eligible := fun t => ∃ h, evalWithAnswerFn h lost = false ∧ hide entry h = t
  have good (h : Hash) (ok : evalWithAnswerFn h lost = false) : eligible (hide entry h) :=
    ⟨h, ok, rfl⟩
  refine (event_le_loop entry _ _ J msgIn len hn hk (message_eq load) eligible safe
    ?_ ?_ ?_ ?_).trans ?_
  · rintro _ ⟨h, ok, rfl⟩
    exact init h ok
  · rintro _ ⟨h, ok, rfl⟩
    exact rates h ok
  · rintro h ⟨g, ok, e⟩
    apply reads
    rw [← hide_key entry lost sep h, ← e, hide_key entry lost sep g, ok]
  · intro h event
    simp only [withKeyEvent, evalWithAnswerFn_bind, evalWithAnswerFn_pure] at event
    exact ⟨good h event.1, sign_failure_gaveUp J sk msgIn h (sim h event.1)
      paid fits room event.2⟩
  · norm_num [ENNReal.ofReal_div_of_pos, ENNReal.ofReal_pow]
end

#print axioms message_eq
#print axioms sampled_visit
#print axioms sign_failure_gaveUp
#print axioms sign_failure_le
end
end Uniform2752.Loop
