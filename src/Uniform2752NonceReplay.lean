import Uniform2752ReaderPopulationGrid

/-! The real copy and the service copy have different stopping rules. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 2000

variable {P Z A : Type}

/-- Classification is needed only on the clear witness, including paid misses.
The externalAsk case ranges over every deleted nonce, including unexamined ones. -/
theorem throughLaunch (w z : Z) (stop : ℕ) (run : Z → ℕ → A)
    (deleted externalAsk released input : ℕ → Prop)
    -- A5 visit trace (astra-w19), R9a scan (astra-w18).
    (trace : ∀ i < stop, deleted i → externalAsk i)
    -- All five genuine nonce packets (astra-w23).
    (gateCoverage : ∀ i < stop, deleted i → externalAsk i → ¬ released i → input i)
    -- ReaderGrantClosure2752 (astra-w16).
    (grantLocality : ∀ i < stop, ¬ released i)
    (clear : ∀ i < stop, ¬ input i)
    (init : run w 0 = run z 0)
    (step : ∀ i < stop, run w i = run z i → ¬ deleted i →
      run w (i+1) = run z (i+1)) :
    ∀ i ≤ stop, run w i = run z i := by
  intro i
  induction i with
  | zero => exact fun _ => init
  | succ i ih =>
    intro hi
    have h : i < stop := hi
    exact step i h (ih h.le) fun d =>
      clear i h (gateCoverage i h d (trace i h d) (grantLocality i h))

/-- The predicates at the common state of the new copy. A changed prescription
may affect the tape but coupling only compares against the new destination. -/
theorem untilMid (i : ℕ) (agree sign fresh input mid : ℕ → Prop)
    (init : agree 0)
    -- Recovery from the destination restriction (astra-w23).
    (localRecordRecovery : ∀ u < i, agree u → fresh u → input u → mid u)
    -- R9a writer (astra-w18), exclusion (astra-w17), Offered Fields (astra-w21),
    -- producer searches (worker 12), selected witness and cap bridge (astra-w16).
    (writer : ∀ u < i, agree u → sign u → agree (u+1))
    (coupled : ∀ u < i, agree u → fresh u → ¬ input u → agree (u+1))
    (other : ∀ u < i, agree u → ¬ sign u → ¬ fresh u → agree (u+1)) :
    (∀ u ≤ i, agree u) ∨ ∃ u < i, mid u ∧ ∀ j ≤ u, agree j := by
  suffices ∀ k ≤ i, (∀ u ≤ k, agree u) ∨ ∃ u < k, mid u ∧ ∀ j ≤ u, agree j from
    this i le_rfl
  intro k
  induction k with
  | zero => exact fun _ => Or.inl (fun u hu => by simpa [Nat.eq_zero_of_le_zero hu] using init)
  | succ k ih =>
    intro hk
    have lt : k < i := hk
    rcases ih lt.le with a | ⟨u,h,m,b⟩
    · by_cases m : mid k
      · exact Or.inr ⟨k,Nat.lt_succ_self _,m,a⟩
      left
      intro u hu
      rcases Nat.eq_or_lt_of_le hu with rfl | l
      · have ak := a k le_rfl
        by_cases s : sign k
        · exact writer k lt ak s
        by_cases f : fresh k
        · exact coupled k lt ak f (fun e => m (localRecordRecovery k lt ak f e))
        exact other k lt ak s f
      · exact a u (Nat.le_of_lt_succ l)
    · exact Or.inr ⟨u,Nat.lt_succ_of_lt h,m,b⟩

/-- The call instruction on the new real path determines the place. -/
theorem ordinalInj (ord : P → Fin (2^40) × Fin 15)
    (atCall : Fin (2^40) × Fin 15 → Option P)
    (replay : ∀ p, atCall (ord p) = some p) :
    Function.Injective ord := by
  intro p q h
  exact Option.some.inj ((replay p).symm.trans ((congrArg atCall h).trans (replay q)))

#print axioms throughLaunch
#print axioms untilMid
#print axioms ordinalInj
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce
