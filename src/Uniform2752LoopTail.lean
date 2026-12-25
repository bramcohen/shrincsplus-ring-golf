import Uniform2752Loop
import Uniform2752RetryAdapter
import HonestSaltQueries

/-! The early-failure mass of the 2,752 signing loop (`Uniform2752Loop`), through the salt
embedding of `HonestSaltQueries` (`SaltWire.earlyMass_le`, whose mechanism is `saltSplit`).

For a fixed side-information value `y` (the table outside the salt window) the tape
`i ↦ h (stream s (h seed) i)` is uniform, and the loop under the hash `h` is the contributor's
`exhausted` with that tape (`exhausted_congr`, `gaveUp_iff`).  Concretely:

* the start salt of the loop is `first y = start (y seedIndex) = start (h seed)`;
* the attempt with `n` fuel left (index `i = fuel - 1 - n` of the tape) queries
  `msg (nonce base fuel n) m`; with `hmsg : msg r m = SaltWire.message s r` and `stream_index`
  this IS the tape entry `h (stream s (h seed) i)`;
* `visitY y` decides one attempt from the tape digest `a` and from the evaluation of `J.visit`
  under `env y`, a hash that is a function of `y` alone.

Hypotheses that the candidate supplies (none is proved here):

* `hmsg`: the loop's message query is the salt window of `SaltWire.message` for the machine
  state `s`.  Nothing links `s` to a program.
* `local_`: on every early failure, `J.visit` evaluates under the real table `h` as under
  `env y`; i.e. the visit does not read (and does not look ahead into) an address of the salt
  window.  A reuse or look-ahead of a window address is NOT modelled as fresh: this hypothesis
  must still hold for it.
* `giveUp`: on every early failure (outside the key event, below the cutoff, no output) the loop
  of the signer, started with fuel `fuel`, no slot used and the empty history, gives up.  This is
  the bridge that is missing: `EarlyFailure` (`HonestSignCutoff`) is stated for a `Submission`
  run `p`, the loop here is an `Effect`; no module identifies `p` with `loop`.
* `rates`: `AbsoluteRates`, per attempt on the invariant `safe y`, for EVERY `y` (the worst case
  over the other hash outputs, not their average): skip mass at most `1 - 1/120000` and retry
  mass at most `1/10^10`.  This is the hypothesis the candidate search must meet.

`SaltWire.earlyMass_le` is fixed at the bound it is given; here the bound is `1/2^395` (25 slots
through `failure_tail_of_absolute`).  `CostBound.earlyMass_le_of_queries` is a parallel generic
version fixed at `2^-389` and 26 slots. -/
namespace Uniform2752.Loop
open ShrincsGolf RiscvZkvm.Rv64 OracleComp Alias29.Contest Alias29.SignRetry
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

/-- One attempt: the digest `a` is given, everything else the visit reads is under `h`. -/
def stepWith (J : Job Pl Out) (base : Salt) (top : ℕ) (h : Hash) (n : ℕ) (fs : History Pl)
    (a : RawDigest) : Decision (History Pl) :=
  match J.select fs a with
  | none => .skip fs
  | some s =>
    match evalWithAnswerFn h (J.visit (nonce base top n) a s) with
    | .inl stage => .retry (⟨s, stage⟩ :: fs)
    | .inr _ => .issue

theorem step_eq (J : Job Pl Out) (m : Message) (base : Salt) (top : ℕ) (h : Hash) (n : ℕ)
    (fs : History Pl) :
    step J m base top h n fs = stepWith J base top h n fs (h (msg (nonce base top n) m)) := rfl

theorem stepWith_congr (J : Job Pl Out) (base : Salt) (top : ℕ) (h h' : Hash) (n : ℕ)
    (fs : History Pl) (a : RawDigest)
    (H : ∀ r a' pl, evalWithAnswerFn h (J.visit r a' pl) = evalWithAnswerFn h' (J.visit r a' pl)) :
    stepWith J base top h n fs a = stepWith J base top h' n fs a := by
  simp only [stepWith, H]

/-- The `Visit` over the digest tape, for the hash `env` read off the side information. -/
def visitY (J : Job Pl Out) (base : Salt) (top : ℕ) (env : Hash) :
    Visit (History Pl) RawDigest := fun n _ fs a => stepWith J base top env n fs a

/-- `exhausted` only depends on the decisions: tape index `i` is visited with `n - 1 - i`. -/
theorem exhausted_congr {S A B : Type} (v : Visit S A) (w : Visit S B) :
    ∀ (n k : ℕ) (s : S) (t : Fin n → A) (u : Fin n → B),
      (∀ (i : Fin n) k' s', v (n - 1 - i) k' s' (t i) = w (n - 1 - i) k' s' (u i)) →
      exhausted v n k s t = exhausted w n k s u := by
  intro n
  induction n with
  | zero => intro k s t u _; simp [exhausted]
  | succ n ih =>
    intro k s t u H
    cases k with
    | zero => simp [exhausted]
    | succ k =>
      have h0 : v n k s (t 0) = w n k s (u 0) := by
        have := H 0 k s
        have e : n + 1 - 1 - ((0 : Fin (n+1)) : ℕ) = n := by simp
        rwa [e] at this
      have tail : ∀ (i : Fin n) k' s', v (n - 1 - i) k' s' (t i.succ) =
          w (n - 1 - i) k' s' (u i.succ) := by
        intro i k' s'
        have := H i.succ k' s'
        have e : n + 1 - 1 - (i.succ : ℕ) = n - 1 - (i : ℕ) := by rw [Fin.val_succ]; omega
        rwa [e] at this
      simp only [exhausted]
      rw [h0]
      cases hd : w n k s (u 0) with
      | issue => rfl
      | skip t' => exact ih (k+1) t' _ _ tail
      | retry t' => exact ih k t' _ _ tail

attribute [local irreducible] SaltWire.start SaltWire.stream SaltWire.message

/-- The cover for one table: the loop gives up under `h` iff `exhausted` on the digest tape.
`a` is any seed answer; `env` any hash with the same visit evaluations as `h`. -/
theorem cover_core (J : Job Pl Out) (m : Message) (s : MachineState) {fuel slots : ℕ}
    (len : fuel ≤ 2^64) (hmsg : ∀ r, msg r m = SaltWire.message s r)
    (h env : Hash) (a : BitVec 256)
    (local_ : ∀ r a' pl, evalWithAnswerFn h (J.visit r a' pl) = evalWithAnswerFn env (J.visit r a' pl))
    (gave : (evalWithAnswerFn h (loop J m (SaltWire.start a) fuel slots fuel 0 [])).isNone = true) :
    exhausted (visitY J (SaltWire.start a) fuel env) fuel slots []
      (fun i : Fin fuel => h (SaltWire.stream s a (BitVec.ofNat 64 i.val))) = true := by
  have g := (gaveUp_iff J m (SaltWire.start a) fuel slots h fuel 0 [] (Nat.zero_le _)).mp gave
  rw [Nat.sub_zero] at g
  refine (exhausted_congr (visitAt J m (SaltWire.start a) fuel h)
    (visitY J (SaltWire.start a) fuel env) fuel slots [] (fun _ => ()) _ ?_).symm.trans g
  intro i k' fs'
  have hn' : nonce (SaltWire.start a) fuel (fuel - 1 - (i : ℕ)) =
      SaltWire.start a + ((i : ℕ) : SaltWire.Salt) := by
    unfold nonce
    rw [show fuel - 1 - (fuel - 1 - (i : ℕ)) = i by omega]
  have dig : h (msg (nonce (SaltWire.start a) fuel (fuel - 1 - (i : ℕ))) m) =
      h (SaltWire.stream s a (BitVec.ofNat 64 i.val)) := by
    rw [SaltWire.stream_index len, hmsg, hn']
  change step J m (SaltWire.start a) fuel h (fuel - 1 - (i : ℕ)) fs' =
    stepWith J (SaltWire.start a) fuel env (fuel - 1 - (i : ℕ)) fs'
      (h (SaltWire.stream s a (BitVec.ofNat 64 i.val)))
  rw [step_eq, dig]
  exact stepWith_congr J _ _ _ _ _ _ _ local_

/-- The retry tail of one frame, from `AbsoluteRates` on the invariant. -/
theorem paid_core {fuel slots : ℕ} (hn : 2^25 ≤ fuel) (hk : 25 ≤ slots)
    (visit : Visit (History Pl) RawDigest) (safe : History Pl → Prop) (init : safe [])
    (r : AbsoluteRates visit safe fuel slots) :
    failure visit fuel slots [] ≤ (1 : ℚ) / 2^395 :=
  failure_tail_of_absolute visit safe fuel slots r.skip r.retry r.next hn hk [] init

open Alias29.Contest.SaltWire (prepare addresses seedIndex first)

/-- The early-failure mass of the loop is at most `1/2^395`, from the per-frame bounds for every
side-information value (see the module docstring for the hypotheses and what is missing). -/
theorem earlyMass_le_loop {α : Type} {p : OracleComp HashSpec (RunResult α)}
    (model : CostBound p BUDGET_SIGN) (lost : OracleComp HashSpec Bool) (s : MachineState)
    (J : Job Pl Out) (m : Message) {fuel slots : ℕ}
    (len : fuel ≤ 2^64) (hn : 2^25 ≤ fuel) (hk : 25 ≤ slots)
    (hmsg : ∀ r, msg r m = SaltWire.message s r)
    (env : Outside (addresses model lost s) → Hash)
    (safe : Outside (addresses model lost s) → History Pl → Prop)
    (init : ∀ y, safe y [])
    (rates : ∀ y, AbsoluteRates (visitY J (first model lost s y) fuel (env y)) (safe y) fuel slots)
    (local_ : ∀ g, (prepare model lost s).EarlyFailure lost g → ∀ r a pl,
      evalWithAnswerFn (extend (prepare model lost s).queries ∅ g) (J.visit r a pl) =
        evalWithAnswerFn (env (fun x => g x.val)) (J.visit r a pl))
    (giveUp : ∀ g, (prepare model lost s).EarlyFailure lost g →
      (evalWithAnswerFn (extend (prepare model lost s).queries ∅ g)
        (loop J m (SaltWire.start ((extend (prepare model lost s).queries ∅ g) (SaltWire.seed s)))
          fuel slots fuel 0 [])).isNone = true) :
    (prepare model lost s).earlyMass lost ≤ (((1 : ℚ) / 2^395 : ℚ) : ℝ) := by
  refine SaltWire.earlyMass_le model lost s (slots := slots) (bound := (1 : ℚ) / 2^395) len
    (fun y => visitY J (first model lost s y) fuel (env y)) (fun _ => []) ?_ ?_
  · intro y
    exact paid_core hn hk _ (safe y) (init y) (rates y)
  · intro g hg h y
    have read (q : (prepare model lost s).queries) : h q.val = g q := by
      simp [h, extend, q.property]
    have hseed : h (SaltWire.seed s) = y (seedIndex model lost s) :=
      read (seedIndex model lost s).val
    have hfirst : first model lost s y = SaltWire.start (h (SaltWire.seed s)) := by
      unfold SaltWire.first
      rw [hseed]
    beta_reduce
    rw [hfirst]
    exact cover_core J m s len hmsg h (env y) (h (SaltWire.seed s)) (local_ g hg) (giveUp g hg)

#print axioms exhausted_congr
#print axioms earlyMass_le_loop
end
end Uniform2752.Loop
