import Uniform2752LargeSweepProducts
import Uniform2752LargeSweepFibers

/-!
# Entry 48 (`3.1.1.5.4`): `PriceEight`

Directed sweep bound over the eight endpoints (`true false`) with `pred8` and
`Schedule.directed8` (`SweepEight2752.md`).
-/

set_option autoImplicit false

open Short2755.Primary.RootGame.Alias29.Reentry
open Short2755.Primary.RootGame.Alias29.Reentry.LargePort
open Short2755.Primary.RootGame.Alias29.Reentry.LargePort.SweepMatrix
open Finset Contacts Paths Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical

noncomputable section

def pred8 (e : ℕ) : ℕ :=
  ((MiddleBand.endpoints true false).filter (· < e)).sup id

def Short2755.Primary.RootGame.Alias29.Reentry.LargePort.SweepMatrix.Schedule.directed8
    (s : Schedule) (k : Fin 3) (q e : ℕ) : ℚ :=
  quote (startMass k q) (s.terminal e)
    ((s.blocks e).map (splitBlock (pred8 e) e)) (decide (e = 1))

private theorem bracket8 {e m : ℕ} (he : e ∈ MiddleBand.endpoints true false) :
    MiddleBand.bracket (MiddleBand.endpoints true false) m e ↔
      m ≤ e ∧ (e = 1 ∨ pred8 e < m) := by
  have first : 1 ∈ MiddleBand.endpoints true false := by simp [MiddleBand.endpoints]
  have pos : ∀ f ∈ MiddleBand.endpoints true false, 1 ≤ f := by
    intro f hf
    simp [MiddleBand.endpoints] at hf
    omega
  constructor
  · rintro ⟨h, least⟩
    refine ⟨h, ?_⟩
    by_cases h1 : e = 1
    · exact Or.inl h1
    right
    have hm : 0 < m := by
      have := pos e he
      by_contra! z
      have := least 1 first (by omega)
      omega
    suffices pred8 e ≤ m - 1 by omega
    apply Finset.sup_le_iff.mpr
    intro f hf
    obtain ⟨mem, lt⟩ := Finset.mem_filter.mp hf
    change f ≤ m - 1
    by_contra! gt
    exact (not_le.mpr lt) (least f mem (by omega))
  · rintro ⟨h, one | gt⟩
    · exact ⟨h, fun f hf _ => one.le.trans (pos f hf)⟩
    refine ⟨h, fun f hf mf => ?_⟩
    by_contra! lt
    have le : f ≤ pred8 e := Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨hf, lt⟩)
    omega

private theorem peak8 {q : ℕ} (k : Fin 3) (a : Bucket q) (r : Ticket)
    {e : ℕ} (he : e ∈ MiddleBand.endpoints true false) :
    MiddleBand.atPeak k true false e a r ↔
      MiddleBand.sweepAllowed (MiddleBand.physical k q) a r ∧
      accepts (pred8 e) e (decide (e = 1)) (encode k a r).2 := by
  have pc : MiddleBand.atPeak k true false e a r ↔
      MiddleBand.sweepAllowed (MiddleBand.physical k q) a r ∧
        (∀ b, MiddleBand.adjusted k a r b (MiddleBand.survivors k a r b) ≤ e) ∧
        (e = 1 ∨ ∃ b, pred8 e < MiddleBand.adjusted k a r b (MiddleBand.survivors k a r b)) := by
    unfold MiddleBand.atPeak
    rw [bracket8 he, MiddleBand.peak_le, ← not_le, MiddleBand.peak_le, not_forall]
    simp only [not_le]
    rfl
  rw [pc]
  constructor
  · rintro ⟨allowed, hi, lo⟩
    refine ⟨allowed, ?_⟩
    obtain ⟨_, _, exactExit, late⟩ := encode_exact k a r allowed
    constructor
    · intro b
      by_cases hb : b.val < 9
      · exact (exactExit ⟨b.val, hb⟩).le.trans (hi _)
      · rw [late b (by omega)]
        exact Nat.zero_le _
    · rcases lo with one | ⟨i, gt⟩
      · exact Or.inl (decide_eq_true one)
      · exact Or.inr ⟨⟨i.val, by omega⟩, gt.trans_le (exactExit i).symm.le⟩
  · rintro ⟨allowed, hi, lo⟩
    refine ⟨allowed, ?_, ?_⟩
    · obtain ⟨_, _, exactExit, _⟩ := encode_exact k a r allowed
      intro i
      rw [← exactExit i]
      exact hi ⟨i.val, by omega⟩
    · obtain ⟨_, _, exactExit, late⟩ := encode_exact k a r allowed
      rcases lo with one | ⟨b, gt⟩
      · exact Or.inl (of_decide_eq_true one)
      · by_cases hb : b.val < 9
        · right
          refine ⟨⟨b.val, hb⟩, ?_⟩
          rw [← exactExit ⟨b.val, hb⟩]
          exact gt
        · rw [late b (by omega)] at gt
          omega

theorem Ready2752.PriceEight.checked
    (k : Fin 3) (q : ℕ) (s : Schedule)
    (cap : ∀ e ∈ MiddleBand.endpoints true false, ∀ h : History,
      accepts (pred8 e) e (decide (e = 1)) h.2 →
      prob q (fun a r =>
        (Event.regular k a r ∧ MiddleBand.atPeak k true false e a r) ∧
          encode k a r = h) ≤
        startMass k q h.1 * productMass (s.terminal e) (s.block e) h.1 h.2)
    (budget : W k q * (MiddleBand.sweepCharge k q +
      ∑ e ∈ MiddleBand.endpoints true false, s.directed8 k q e) ≤ sweepTicks k q) :
    W k q * (MiddleBand.sweepCharge k q + prob q (fun a r =>
      Event.regular k a r ∧ MiddleBand.sweepAllowed (MiddleBand.physical k q) a r))
      ≤ sweepTicks k q := by
  apply le_trans _ budget
  apply mul_le_mul_of_nonneg_left _ (W_nonneg k q)
  apply add_le_add le_rfl
  refine (MiddleBand.partition k true false (fun a r => Event.regular k a r) (q := q)).le.trans ?_
  refine sum_le_sum fun e he => ?_
  have hfib : prob q (fun a r => Event.regular k a r ∧ MiddleBand.atPeak k true false e a r) ≤
      ∑ i, startMass k q i * walk (pred8 e) e (s.terminal e) (s.blocks e) (decide (e = 1)) i := by
    rw [fiber_sum (encode k) (fun a r => Event.regular k a r ∧ MiddleBand.atPeak k true false e a r)]
    have hsum : (∑ h : History,
        startMass k q h.1 * traceMass (pred8 e) e (s.terminal e) (s.block e)
          (decide (e = 1)) h.1 h.2) =
        ∑ i, startMass k q i * walk (pred8 e) e (s.terminal e) (s.blocks e) (decide (e = 1)) i := by
      rw [Fintype.sum_prod_type]
      simp only [← mul_sum, trace_sum, Schedule.blocks]
    rw [← hsum]
    refine sum_le_sum fun h _ => ?_
    rw [trace_gate]
    split
    · exact cap e he h (by assumption)
    · rename_i bad
      have empty : ∀ a r, ¬ ((Event.regular k a r ∧ MiddleBand.atPeak k true false e a r) ∧
          encode k a r = h) := by
        rintro a r ⟨⟨_, pk⟩, rfl⟩
        exact bad ((peak8 k a r he).mp pk).2
      simp [prob, avg, Masks.ind, empty]
  exact hfib.trans (walk_le _ _ _ _ _ _ (startMass_nonneg k q))

#print axioms Ready2752.PriceEight.checked

end
