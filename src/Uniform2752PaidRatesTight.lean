import Uniform2752PaidFacts2Tape
import Uniform2752DigestFrame

/-! Section 3.3. DRAFT (not compiled; no toolchain). Closes the `skip` and `retry` hypotheses of
`paid_of_rates` (Uniform2752PaidFacts2Tape) with the tight constants of `nonSkip` and `retryCap`.

WHAT IS PROVED (from main's lemmas only):
* joint draw = comparison frame: the visit of `Access.joint (loopAt ..) (refreshG cj) g` at the
  draw `z = (b, u)` is `lift w (Refresh.frame .. (g, st.2) z)`. Same proof as the `eq` inside
  `rates_run` (`visit_eq_attempt` + `Refresh.eqFrame_run`), since `refreshG cj n k st b g u` is
  the first component of `Refresh.refresh (cj.keep st.1) n (g, st.2) (b, u)`.
* skip: `Digest.skip_le` gives `<= 1 - floor fs.length`; `floor_le` gives `>= 123456/10^10`
  for `fs.length < 26`; at the first slot (`fs = []`) `floor 0 = acceptance >= 13204647/10^12`
  (new lemma `acceptance_ge`, kernel arithmetic, checked in C++/GMP).
* retry: `FreshRetry.frame_le` gives `ceiling fs.length`; `ceiling_le` gives `<= 25814/10^15`
  for `fs.length < 26`, `ceiling_zero` gives `<= 24106/10^15` at `fs = []`.

WHAT IS STILL ASSUMED (exactly):
* `first`: a ready state with `slots` slots left has the empty history. This is the counter
  invariant `st.1.length + k = 26` (`next_counters` preserves it, `ready_start` starts it), but
  `RunJob.ready` is an opaque field, so it is a hypothesis here (it can be made a field of
  `RunJob` or follow from the `ready` of `candidate_strong`).
  It is needed: `floor 1 < 13204647/10^12`.
* `loaded`, `family`: the two arguments of `visit_eq_attempt` (`candidate_strong R G loaded`
  has them; the `Prices` quotes `cost` stay a hypothesis, they need the image). -/
namespace Uniform2752.GiveUp
open ShrincsGolf OracleComp OracleComp.EvalDist RiscvZkvm.Rv64
open Alias29.Contest Alias29.Contest.SaltWire Alias29.SignRetry
open Uniform2754.Calls.Digest (Stage)
open Uniform2752.Loop (Job History nonce baseOf nonce_index Loaded)
open ShrincsGolfCandidate.Match
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
attribute [local irreducible] footprint seed message index stream

/-! ### Constants -/

/-- The exact first-slot floor: `floor 0 = acceptance`. Main has only the upper cap. -/
theorem acceptance_ge : (13204647/10^12 : ℚ) ≤ Digest.acceptance := by decide +kernel

theorem floor_zero_ge : (13204647/10^12 : ℚ) ≤ Digest.floor 0 := by
  unfold Digest.floor
  simp only [Nat.cast_zero, zero_mul, sub_zero]
  exact acceptance_ge

/-- The constant `nonSkip slots k` is below the digest floor of any admissible history. -/
theorem nonSkip_le_floor (slots k : ℕ) (fs : History Digest.Place) (hj : fs.length < 26)
    (first : k = slots → fs = []) :
    Alias29.SignRetry.PaidLoop.Allowance.nonSkip slots k ≤ (Digest.floor fs.length : ℝ) := by
  unfold Alias29.SignRetry.PaidLoop.Allowance.nonSkip
  split_ifs with h
  · rw [first h, List.length_nil]
    have q := (Rat.cast_le (K := ℝ)).mpr floor_zero_ge
    push_cast at q
    exact q
  · have q := (Rat.cast_le (K := ℝ)).mpr (Digest.floor_le hj)
    push_cast at q
    exact q

/-- The retry ceiling of any admissible history is below `retryCap slots k`. -/
theorem ceiling_le_retryCap (slots k : ℕ) (fs : History Digest.Place) (hj : fs.length < 26)
    (first : k = slots → fs = []) :
    ((FreshRetry.ceiling fs.length : ℚ) : ℝ) ≤
      Alias29.SignRetry.PaidLoop.Allowance.retryCap slots k := by
  unfold Alias29.SignRetry.PaidLoop.Allowance.retryCap
  split_ifs with h
  · rw [first h, List.length_nil]
    have q := (Rat.cast_le (K := ℝ)).mpr FreshRetry.ceiling_zero
    push_cast at q
    exact q
  · have q := (Rat.cast_le (K := ℝ)).mpr (FreshRetry.ceiling_le hj)
    push_cast at q
    exact q

/-! ### The joint draw is the comparison frame -/

section Joint
variable {Out : Type} {s : MachineState} {m : Message} {D : Finset Query} {mark : Digest.Mark}
  {visit : Salt → BitVec 256 → Digest.Place → OracleComp HashSpec (Stage ⊕ Out)}

theorem skipped_lift (w : Fin (2^25) → BitVec 256) (d : Decision (History Digest.Place)) :
    skipped (lift w d) = skipped d := by
  cases d <;> rfl

theorem retried_lift (w : Fin (2^25) → BitVec 256) (d : Decision (History Digest.Place)) :
    retried (lift w d) = retried d := by
  cases d <;> rfl

private theorem skipped_frame_tight {N n : ℕ} [NeZero N] (fs : History Digest.Place)
    (locked : Set D) (x : RetryPrefix.Env D N) (a : BitVec 256) (w : D → BitVec 256) :
    skipped (Refresh.frame (job mark visit) s n fs locked x (a, w)) =
      if Digest.select mark fs a = none then 1 else 0 := by
  simp only [Refresh.frame, Refresh.attempt, Refresh.current, job]
  cases e : Digest.select mark fs a with
  | none => simp [skipped]
  | some p =>
    try simp only []
    split <;> simp [skipped]

private theorem selected_frame_tight {N n : ℕ} [NeZero N] (fs : History Digest.Place)
    (locked : Set D) (x : RetryPrefix.Env D N) (a : BitVec 256) (w : D → BitVec 256)
    (h : retried (Refresh.frame (job mark visit) s n fs locked x (a, w)) = 1) :
    ∃ p, Digest.select mark fs a = some p := by
  cases e : Digest.select mark fs a with
  | some p => exact ⟨p, rfl⟩
  | none =>
    exfalso
    simp only [Refresh.frame, Refresh.attempt, Refresh.current, job, e] at h
    simp [retried] at h

/-- The visit of the joint loop (salt answer `z.1`, outside repaint `z.2`) is the frame. -/
theorem joint_visit_eq (cj : RunJob s m D mark visit) (T : Tariff) (loaded : Loaded s m)
    (family : ∀ h : Hash, Uniform2752.Loop.VisitReads (job mark visit) s (2^25) h)
    {n k : ℕ} (st : St) (g : D → BitVec 256) (hn : n < 2^25)
    (ready : cj.ready (n+1) (k+1) st.1 (g, st.2)) (z : BitVec 256 × (D → BitVec 256)) :
    (Alias29.SignRetry.PaidLoop.Access.joint (loopAt T mark visit m s D) (refreshG cj) g).visit
        n k st z =
      lift (Function.update st.2 (Refresh.pos (2^25) n) z.1)
        (Refresh.frame (job mark visit) s n st.1 (cj.locked st.1) (g, st.2) z) := by
  have len : (2^25 : ℕ) ≤ 2^64 := by decide +kernel
  have h1 := visit_eq_attempt T loaded len family
    (Refresh.paint (cj.keep st.1 z.1) g z.2) k hn st z.1
  have h2 : RetryPrefix.attempt (job mark visit) m s D (2^25) n k st.1
      (Refresh.refresh (cj.keep st.1) n (g, st.2) z) =
      Refresh.frame (job mark visit) s n st.1 (cj.locked st.1) (g, st.2) z := by
    refine Eq.trans ?_ (Refresh.eqFrame_run (cj.safe st.1)
      (table_visible len n (Refresh.refresh (cj.keep st.1) n (g, st.2) z))
      (cj.fresh_covers n k st.1 (g, st.2) ready z) loaded len hn)
    rfl
  exact h1.trans (congrArg (lift _) h2)

/-! ### The two rates -/

/-- `skip` of `paid_of_rates`, with the tight `nonSkip`. -/
theorem joint_skip (cj : RunJob s m D mark visit) (T : Tariff) (slots : ℕ) (loaded : Loaded s m)
    (family : ∀ h : Hash, Uniform2752.Loop.VisitReads (job mark visit) s (2^25) h)
    (n k : ℕ) (st : St) (g : D → BitVec 256)
    (ready : (access2 cj).ready (n+1) (k+1) st g) (first : k + 1 = slots → st.1 = []) :
    (𝔼 z : BitVec 256 × (D → BitVec 256), (skipped
      ((Alias29.SignRetry.PaidLoop.Access.joint (loopAt T mark visit m s D) (refreshG cj) g).visit
        n k st z) : ℝ)) ≤
      1 - Alias29.SignRetry.PaidLoop.Allowance.nonSkip slots (k+1) := by
  obtain ⟨hn', hk', hr⟩ := ready
  have hn : n < 2^25 := by omega
  have hj := cj.ready_length n k st.1 (g, st.2) hr
  have e : ∀ z : BitVec 256 × (D → BitVec 256),
      (skipped ((Alias29.SignRetry.PaidLoop.Access.joint (loopAt T mark visit m s D)
        (refreshG cj) g).visit n k st z) : ℝ) =
      (skipped (Refresh.frame (job mark visit) s n st.1 (cj.locked st.1) (g, st.2) z) : ℝ) :=
    fun z => by rw [joint_visit_eq cj T loaded family st g hn hr z, skipped_lift]
  refine le_trans (le_of_eq (Finset.expect_congr rfl fun z _ => e z)) ?_
  refine le_trans (Uniform2752.Digest.skip_le mark st.1
    (fun z => Refresh.frame (job mark visit) s n st.1 (cj.locked st.1) (g, st.2) z) ?_) ?_
  · intro a p hp w
    rw [skipped_frame_tight st.1 (cj.locked st.1) (g, st.2) a w, hp]
    simp
  · rw [Rat.cast_sub, Rat.cast_one]
    linarith [nonSkip_le_floor slots (k+1) st.1 hj first]

/-- `retry` of `paid_of_rates`, with the tight `retryCap`. -/
theorem joint_retry (cj : RunJob s m D mark visit) (T : Tariff) (slots : ℕ) (loaded : Loaded s m)
    (family : ∀ h : Hash, Uniform2752.Loop.VisitReads (job mark visit) s (2^25) h)
    (n k : ℕ) (st : St) (g : D → BitVec 256)
    (ready : (access2 cj).ready (n+1) (k+1) st g) (first : k + 1 = slots → st.1 = []) :
    (𝔼 z : BitVec 256 × (D → BitVec 256), (retried
      ((Alias29.SignRetry.PaidLoop.Access.joint (loopAt T mark visit m s D) (refreshG cj) g).visit
        n k st z) : ℝ)) ≤
      Alias29.SignRetry.PaidLoop.Allowance.retryCap slots (k+1) := by
  obtain ⟨hn', hk', hr⟩ := ready
  have hn : n < 2^25 := by omega
  have hj := cj.ready_length n k st.1 (g, st.2) hr
  have e : ∀ z : BitVec 256 × (D → BitVec 256),
      (retried ((Alias29.SignRetry.PaidLoop.Access.joint (loopAt T mark visit m s D)
        (refreshG cj) g).visit n k st z) : ℝ) =
      (retried (Refresh.frame (job mark visit) s n st.1 (cj.locked st.1) (g, st.2) z) : ℝ) :=
    fun z => by rw [joint_visit_eq cj T loaded family st g hn hr z, retried_lift]
  have bound := FreshRetry.frame_le (S := Digest.select mark st.1) (used := Digest.used st.1)
    (frame := fun o : BitVec 256 × (D → BitVec 256) =>
      Refresh.frame (job mark visit) s n st.1 (cj.locked st.1) (g, st.2) o)
    (Digest.acceptance_le mark st.1) (Digest.reuse_le mark st.1)
    (fun a w h => selected_frame_tight st.1 _ (g, st.2) a w h)
    (fun a p hp hu => cj.fresh_visit n k st.1 (g, st.2) hr a p hp hu)
  calc (𝔼 z : BitVec 256 × (D → BitVec 256), (retried
        ((Alias29.SignRetry.PaidLoop.Access.joint (loopAt T mark visit m s D) (refreshG cj) g).visit
          n k st z) : ℝ))
      = 𝔼 z : BitVec 256 × (D → BitVec 256),
          (retried (Refresh.frame (job mark visit) s n st.1 (cj.locked st.1) (g, st.2) z) : ℝ) :=
        Finset.expect_congr rfl fun z _ => e z
    _ = ((𝔼 z : BitVec 256 × (D → BitVec 256),
          retried (Refresh.frame (job mark visit) s n st.1 (cj.locked st.1) (g, st.2) z) : ℚ) : ℝ) :=
        FreshRetry.frame_mean _
    _ ≤ ((FreshRetry.ceiling st.1.length : ℚ) : ℝ) := Rat.cast_le.mpr bound
    _ ≤ _ := ceiling_le_retryCap slots (k+1) st.1 hj first

/-- `paid` for `histV slots` with only `cost`, `first`, `loaded`, `family` as hypotheses. -/
theorem paid_of_rates_tight (cj : RunJob s m D mark visit) (T : Tariff) (slots : ℕ)
    (hslots : 26 ≤ slots) (loaded : Loaded s m)
    (family : ∀ h : Hash, Uniform2752.Loop.VisitReads (job mark visit) s (2^25) h)
    (first : ∀ n (st : St) (g : D → BitVec 256),
      (access2 cj).ready (n+1) slots st g → st.1 = [])
    (cost : ∀ n k (st : St) (g : D → BitVec 256), (access2 cj).ready (n+1) (k+1) st g →
      (Alias29.SignRetry.PaidLoop.Access.joint (loopAt T mark visit m s D) (refreshG cj) g).Prices
        n k st ((Alias29.SignRetry.PaidLoop.Allowance.strictOffers : ℝ) *
          blockRate BUDGET_SIGN ^ 3021005) (blockRate BUDGET_SIGN ^ 2500000)) :
    (access2 cj).Paid (loopAt T mark visit m s D) (histV slots) :=
  paid_of_rates cj T slots hslots cost
    (fun n k st g ready => joint_skip cj T slots loaded family n k st g ready
      (fun h => first n st g (by rw [← h]; exact ready)))
    (fun n k st g ready => joint_retry cj T slots loaded family n k st g ready
      (fun h => first n st g (by rw [← h]; exact ready)))

#print axioms acceptance_ge
#print axioms nonSkip_le_floor
#print axioms ceiling_le_retryCap
#print axioms joint_visit_eq
#print axioms joint_skip
#print axioms joint_retry
#print axioms paid_of_rates_tight
end Joint
end
end Uniform2752.GiveUp
