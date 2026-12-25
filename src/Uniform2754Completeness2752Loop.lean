import Uniform2754Completeness2752
import Uniform2754RetryFrames

/-! The completeness field at 2,752 with the retry loop entering through ONE hypothesis.

`completeness_2752_tail`: the loop enters only through
`loopTail : ∀ sk m, Pr[not lost, gave up, cycles ≤ cap] ≤ 1/2^389`.
Two corollaries supply `loopTail`:

* `completeness_2752_envelope`: the `a`, `b` pair of `RetryBudget.envelope`
  (`a ≥ 1/120000`, `b - a ≤ b/32768`), exactly the hypotheses of `completeness_2752`.
* `completeness_2752_frames`: the absolute pair `s ≤ 1 - 1/120000`, `r ≤ 1/10^10` with the
  recurrence `f (n+1) (k+1) ≤ s * f n (k+1) + r * f n k` (`RetryFrames.frames_tail`, bound
  `1/2^395`).  A frame is the outcome of one attempt of the signing loop for one digest draw:
  a skip (the digest picks no place, or the place is blocked by an earlier visit), or a visit
  (fresh or old place) that either issues a signature or retries, using one rejection.  `s`
  bounds the skip mass and `r` the retry mass of a frame.  The input the candidate must
  supply is the per-place bound `rareFresh`: for every fresh place the probability that the
  attempt retries is at most `1/200000`, together with the skip masses of the 26 histories
  (`Retry.skipMass j ≤ 1 - 1/120000`) and the reuse mass, which give `s` and `r`.  (The math
  note computes the candidate at success ≥ 1.4745/120000 and miss ratio ≤ 0.1818/32768;
  unrefereed.)

The statements are about `s.run`, as for `completeness_2752`. -/
namespace ShrincsGolf.Submission
open Alias29.Contest OracleComp OracleComp.EvalDist
open Short2755.Primary.RootGame.RetryBudget
set_option autoImplicit false

theorem weaken395 : (1 / 2 ^ 395 : ℚ) ≤ 1 / 2 ^ 389 := by
  rw [one_div, one_div]
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))

theorem completeness_2752_tail (s : Submission) (hs : s.sizes = Alias29.U2752.size)
    (lost : SecretKey → OracleComp HashSpec Bool) (eK : ENNReal) (hK : eK ≤ 28 / 2 ^ 133)
    (key : ∀ sk : SecretKey, Pr[fun b : Bool => b = true | withRandomOracle (lost sk)] ≤ eK)
    (P : Programs s.sizes) (agrees : Alias29.U2754.Images.Agrees s P)
    (keygen_total : ∀ (h : Hash) (sk : SecretKey), ∃ pk : PublicKey,
      evalWithAnswerFn h (P .keygen sk) = some pk)
    (issued_verified : ∀ (h : Hash) (sk : SecretKey) (m : Message) (pk : PublicKey)
      (sig : Bytes s.sizes.signature),
      evalWithAnswerFn h (P .keygen sk) = some pk →
      evalWithAnswerFn h (P .sign (sk, m)) = some sig →
      evalWithAnswerFn h (P .verify (m, pk, sig)) = some ())
    (cap : ℕ)
    (loopTail : ∀ (sk : SecretKey) (m : Message),
      Pr[fun p => p.1 = false ∧ p.2.output = none ∧ p.2.cycles ≤ cap |
          withRandomOracle (signedRun s lost sk m)] ≤ 1 / (2 : ENNReal) ^ 389)
    (ρ M : ℝ) (hρ : 0 < ρ)
    (capMoment : ∀ (sk : SecretKey) (m : Message),
      Pr[fun p => cap < p.2.cycles | withRandomOracle (signedRun s lost sk m)] *
        ENNReal.ofReal (ρ ^ cap) ≤ ENNReal.ofReal M)
    (room : M * 2 ^ 388 ≤ ρ ^ cap) : s.Completeness := by
  classical
  have kg := Alias29.U2754.Images.keygen_of_agrees s P agrees keygen_total
  have vs := Alias29.U2754.Images.verify_sign_of_agrees s P agrees issued_verified
  refine s.completeness_of_lost_key_run lost eK (1 / 2 ^ 389 + 1 / 2 ^ 388) kg vs key ?_
    (budget_numbers hK)
  intro sk m
  refine (tail_compose _ _ (fun p => p.1 = false ∧ p.2.output = none ∧ p.2.cycles ≤ cap)
    (fun p => cap < p.2.cycles) (fun p hp => ?_)).trans (add_le_add ?_ ?_)
  · by_cases c : p.2.cycles ≤ cap
    · exact Or.inl ⟨hp.1, hp.2, c⟩
    · exact Or.inr (not_le.mp c)
  · exact loopTail sk m
  · exact cap_tail _ ρ M cap 388 hρ (capMoment sk m) room

theorem completeness_2752_envelope (s : Submission) (hs : s.sizes = Alias29.U2752.size)
    (lost : SecretKey → OracleComp HashSpec Bool) (eK : ENNReal) (hK : eK ≤ 28 / 2 ^ 133)
    (key : ∀ sk : SecretKey, Pr[fun b : Bool => b = true | withRandomOracle (lost sk)] ≤ eK)
    (P : Programs s.sizes) (agrees : Alias29.U2754.Images.Agrees s P)
    (keygen_total : ∀ (h : Hash) (sk : SecretKey), ∃ pk : PublicKey,
      evalWithAnswerFn h (P .keygen sk) = some pk)
    (issued_verified : ∀ (h : Hash) (sk : SecretKey) (m : Message) (pk : PublicKey)
      (sig : Bytes s.sizes.signature),
      evalWithAnswerFn h (P .keygen sk) = some pk →
      evalWithAnswerFn h (P .sign (sk, m)) = some sig →
      evalWithAnswerFn h (P .verify (m, pk, sig)) = some ())
    (f : SecretKey → Message → ℕ → ℕ → ℚ) (a b : ℚ)
    (ha : 1/120000 ≤ a) (hb : b - a ≤ b * D) (le : a ≤ b) (unit : b ≤ 1)
    (start : ∀ sk m k, f sk m 0 k ≤ 1) (stop : ∀ sk m n, f sk m n 0 ≤ 1)
    (recurrence : ∀ sk m n k,
      f sk m (n+1) (k+1) ≤ (1-b) * f sk m n (k+1) + (b-a) * f sk m n k)
    (cap : ℕ)
    (loop : ∀ (sk : SecretKey) (m : Message),
      Pr[fun p => p.1 = false ∧ p.2.output = none ∧ p.2.cycles ≤ cap |
          withRandomOracle (signedRun s lost sk m)] ≤
        ENNReal.ofReal ((f sk m (2^25) 26 : ℚ) : ℝ))
    (ρ M : ℝ) (hρ : 0 < ρ)
    (capMoment : ∀ (sk : SecretKey) (m : Message),
      Pr[fun p => cap < p.2.cycles | withRandomOracle (signedRun s lost sk m)] *
        ENNReal.ofReal (ρ ^ cap) ≤ ENNReal.ofReal M)
    (room : M * 2 ^ 388 ≤ ρ ^ cap) : s.Completeness :=
  s.completeness_2752_tail hs lost eK hK key P agrees keygen_total issued_verified cap
    (fun sk m => (loop sk m).trans (ofReal_f_le389 (f sk m)
      (envelope25 (f sk m) a b ha hb le unit (start sk m) (stop sk m) (recurrence sk m))))
    ρ M hρ capMoment room

theorem completeness_2752_frames (s : Submission) (hs : s.sizes = Alias29.U2752.size)
    (lost : SecretKey → OracleComp HashSpec Bool) (eK : ENNReal) (hK : eK ≤ 28 / 2 ^ 133)
    (key : ∀ sk : SecretKey, Pr[fun b : Bool => b = true | withRandomOracle (lost sk)] ≤ eK)
    (P : Programs s.sizes) (agrees : Alias29.U2754.Images.Agrees s P)
    (keygen_total : ∀ (h : Hash) (sk : SecretKey), ∃ pk : PublicKey,
      evalWithAnswerFn h (P .keygen sk) = some pk)
    (issued_verified : ∀ (h : Hash) (sk : SecretKey) (m : Message) (pk : PublicKey)
      (sig : Bytes s.sizes.signature),
      evalWithAnswerFn h (P .keygen sk) = some pk →
      evalWithAnswerFn h (P .sign (sk, m)) = some sig →
      evalWithAnswerFn h (P .verify (m, pk, sig)) = some ())
    (f : SecretKey → Message → ℕ → ℕ → ℚ) (skip retry : ℚ)
    (hs0 : 0 ≤ skip) (hskip : skip ≤ 1 - 1/120000) (hr0 : 0 ≤ retry) (hretry : retry ≤ 1/10^10)
    (start : ∀ sk m k, f sk m 0 k ≤ 1) (stop : ∀ sk m n, f sk m n 0 ≤ 1)
    (recurrence : ∀ sk m n k,
      f sk m (n+1) (k+1) ≤ skip * f sk m n (k+1) + retry * f sk m n k)
    (cap : ℕ)
    (loop : ∀ (sk : SecretKey) (m : Message),
      Pr[fun p => p.1 = false ∧ p.2.output = none ∧ p.2.cycles ≤ cap |
          withRandomOracle (signedRun s lost sk m)] ≤
        ENNReal.ofReal ((f sk m (2^25) 26 : ℚ) : ℝ))
    (ρ M : ℝ) (hρ : 0 < ρ)
    (capMoment : ∀ (sk : SecretKey) (m : Message),
      Pr[fun p => cap < p.2.cycles | withRandomOracle (signedRun s lost sk m)] *
        ENNReal.ofReal (ρ ^ cap) ≤ ENNReal.ofReal M)
    (room : M * 2 ^ 388 ≤ ρ ^ cap) : s.Completeness :=
  s.completeness_2752_tail hs lost eK hK key P agrees keygen_total issued_verified cap
    (fun sk m => (loop sk m).trans (ofReal_f_le389 (f sk m)
      (le_trans (frames_tail (f sk m) skip retry hs0 hskip hr0 hretry (start sk m) (stop sk m)
        (recurrence sk m)) (weaken395 : (1 / 2 ^ 395 : ℚ) ≤ 1 / 2 ^ 389))))
    ρ M hρ capMoment room

/-- An event that fails for every hash has probability zero under the random oracle. -/
theorem probEvent_withRandomOracle_never {α : Type} (p : OracleComp HashSpec α) (e : α → Prop)
    (h : ∀ g : Hash, ¬ e (evalWithAnswerFn g p)) : Pr[e | withRandomOracle p] = 0 := by
  classical
  rw [← probEvent_evalSPMF (withRandomOracle p),
    withRandomOracle_eager _ (footprint (liftM p : OracleComp World α)) (Finset.Subset.refl _),
    probEvent_evalSPMF, probEvent_map]
  simp [Function.comp_def, h]

/-- With termination: if every sign run takes fewer than `CYCLE_LIMIT` cycles for every hash, the
cycle-cap tail is zero (`cap = CYCLE_LIMIT`, `ρ = 1`, `M = 0`), and the loop enters only through
the event "not lost, gave up" bounded by `1/2^389`. -/
theorem completeness_2752_terminating (s : Submission) (hs : s.sizes = Alias29.U2752.size)
    (lost : SecretKey → OracleComp HashSpec Bool) (eK : ENNReal) (hK : eK ≤ 28 / 2 ^ 133)
    (key : ∀ sk : SecretKey, Pr[fun b : Bool => b = true | withRandomOracle (lost sk)] ≤ eK)
    (P : Programs s.sizes) (agrees : Alias29.U2754.Images.Agrees s P)
    (keygen_total : ∀ (h : Hash) (sk : SecretKey), ∃ pk : PublicKey,
      evalWithAnswerFn h (P .keygen sk) = some pk)
    (issued_verified : ∀ (h : Hash) (sk : SecretKey) (m : Message) (pk : PublicKey)
      (sig : Bytes s.sizes.signature),
      evalWithAnswerFn h (P .keygen sk) = some pk →
      evalWithAnswerFn h (P .sign (sk, m)) = some sig →
      evalWithAnswerFn h (P .verify (m, pk, sig)) = some ())
    (term : ∀ (h : Hash) (sk : SecretKey) (m : Message),
      (evalWithAnswerFn h (s.run .sign (sk, m))).cycles < CYCLE_LIMIT)
    (loopTail : ∀ (sk : SecretKey) (m : Message),
      Pr[fun p => p.1 = false ∧ p.2.output = none |
          withRandomOracle (signedRun s lost sk m)] ≤ 1 / (2 : ENNReal) ^ 389) :
    s.Completeness :=
  s.completeness_2752_tail hs lost eK hK key P agrees keygen_total issued_verified CYCLE_LIMIT
    (fun sk m => (probEvent_mono (fun p _ hp => ⟨hp.1, hp.2.1⟩)).trans (loopTail sk m))
    1 0 one_pos
    (fun sk m => by
      rw [probEvent_withRandomOracle_never _ _ (fun g => by
        simp only [signedRun, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
        exact not_lt.mpr (term g sk m).le)]
      simp)
    (by simp)

#print axioms completeness_2752_tail
#print axioms completeness_2752_terminating
#print axioms completeness_2752_envelope
#print axioms completeness_2752_frames
end ShrincsGolf.Submission
