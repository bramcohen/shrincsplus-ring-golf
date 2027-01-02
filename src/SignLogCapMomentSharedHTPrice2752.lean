import SignLogCapMomentSharedHTCap2752
import SignLogCapMomentHTCouple2752

/-! The one-cylinder ordinary bounds and separate installed HT coefficients.
See docs/reduction/SharedReplayHTCylinderPrice2752.md. -/

namespace Alias29.U2752.LogCap.Price
open ShrincsGolf OracleComp RiscvZkvm.Rv64 Alias29.Contest Alias29.SearchCost
open ShrincsGolfCandidate.Match
open Uniform2752.ChildRepair
open Uniform2752.CountScreen (data newCT)
open Uniform2752.CountScreen.Draw (accept layer)
open Uniform2752.SignSheet15 (ordinaryPrice hardPrice stageA stageF stageBadQ stageFailQ stageVetoQ)
open Uniform2752.Digest (Mark)
open Finset
open scoped BigOperators
open Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000

def htOrdinaryQ (k : Fin 4) : ℚ :=
  ordinaryPrice k * ((data k.val).multiplier : ℚ) / 10 ^ 10

def htFailureQ (k : Fin 4) : ℚ :=
  if k.val < 2 then stageFailQ k else stageBadQ k + stageVetoQ k

/-- The existing HT0 coupling theorem with one reached cylinder as its partition. -/
theorem shared_ht0_ordinary_on_cylinder {D : Finset Query}
    (E pass good : (D → BitVec 256) → Prop) (cost : (D → BitVec 256) → ℕ)
    (S : Finset D) (v : S → BitVec 256) (one : ∀ g, E g ↔ Cyl S v g)
    (carry T : ℕ) (carry_lt : carry < newCT 1)
    (ask : ℕ → List (BitVec 256) →
      Option (Unread S × (TreeSite Uniform2752.Trees.ht0 ⊕ Fin 898520)))
    (bound : ∀ z₀ ω₀,
      let g := mergeCyl S v z₀
      let ω := (ordinalCouple ask T (z₀, ω₀)).2
      let tree := ansTreeEquiv Uniform2752.Trees.ht0 (fun x => ω (Sum.inl x))
      let offers := fun k : Fin 898520 => ω (Sum.inr k)
      let acc := accept 1 carry (fun d => decide ((layer 1).Screened d))
      let triesUsed := tries acc offers (List.finRange 898520)
      pass g → good g →
        cost g ≤ 570411 + triesUsed +
          WShape 1 Uniform2752.Trees.ht0 (resTreeOf Uniform2752.Trees.ht0 tree) triesUsed) :
    (𝔼 g, if E g ∧ pass g ∧ good g then blockRate BUDGET_SIGN ^ cost g else 0) ≤
      (htOrdinaryQ 1 : ℝ) * (𝔼 g, if E g then (1 : ℝ) else 0) := by
  have partition : ∀ g, E g ↔ ∃ _ : Unit, Cyl S v g :=
    fun g => (one g).trans ⟨fun h => ⟨(), h⟩, fun ⟨_, h⟩ => h⟩
  have coupled := ht0_hcouple_concrete E pass good cost (fun _ : Unit => S) (fun _ => v)
    partition (fun _ _ _ _ _ => Subsingleton.elim _ _) (fun _ => carry) (fun _ => carry_lt)
    (fun _ => T) (fun _ => ask) (fun _ z₀ ω₀ => bound z₀ ω₀)
  have prob : 0 ≤ 𝔼 g, if E g then (1 : ℝ) else 0 :=
    expect_nonneg fun g _ => by split <;> norm_num
  have numeric := ht0_salt_step_density_bound 898520 htResidueDensity
    (zero_le_one.trans one_le_htResidueDensity) le_rfl
  exact coupled.trans (mul_le_mul_of_nonneg_right
    (by simpa only [htOrdinaryQ, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat, Rat.cast_natCast]
      using numeric) prob)

/-- The existing HT1 coupling theorem with one reached cylinder as its partition. -/
theorem shared_ht1_ordinary_on_cylinder {D : Finset Query}
    (E pass good : (D → BitVec 256) → Prop) (cost : (D → BitVec 256) → ℕ)
    (S : Finset D) (v : S → BitVec 256) (one : ∀ g, E g ↔ Cyl S v g)
    (carry T : ℕ) (carry_lt : carry < newCT 2)
    (ask : ℕ → List (BitVec 256) →
      Option (Unread S × (TreeSite Uniform2752.Trees.ht1 ⊕ Fin 1090041)))
    (bound : ∀ z₀ ω₀,
      let g := mergeCyl S v z₀
      let ω := (ordinalCouple ask T (z₀, ω₀)).2
      let tree := ansTreeEquiv Uniform2752.Trees.ht1 (fun x => ω (Sum.inl x))
      let offers := fun k : Fin 1090041 => ω (Sum.inr k)
      let acc := accept 2 carry (fun d => decide ((layer 2).Screened d))
      let triesUsed := tries acc offers (List.finRange 1090041)
      pass g → good g →
        cost g ≤ 917683 + triesUsed +
          WShape 2 Uniform2752.Trees.ht1 (resTreeOf Uniform2752.Trees.ht1 tree) triesUsed) :
    (𝔼 g, if E g ∧ pass g ∧ good g then blockRate BUDGET_SIGN ^ cost g else 0) ≤
      (htOrdinaryQ 2 : ℝ) * (𝔼 g, if E g then (1 : ℝ) else 0) := by
  have partition : ∀ g, E g ↔ ∃ _ : Unit, Cyl S v g :=
    fun g => (one g).trans ⟨fun h => ⟨(), h⟩, fun ⟨_, h⟩ => h⟩
  have coupled := ht1_hcouple_concrete E pass good cost (fun _ : Unit => S) (fun _ => v)
    partition (fun _ _ _ _ _ => Subsingleton.elim _ _) (fun _ => carry) (fun _ => carry_lt)
    (fun _ => T) (fun _ => ask) (fun _ z₀ ω₀ => bound z₀ ω₀)
  have prob : 0 ≤ 𝔼 g, if E g then (1 : ℝ) else 0 :=
    expect_nonneg fun g _ => by split <;> norm_num
  have numeric := ht1_salt_step_density_bound 1090041 htResidueDensity
    (zero_le_one.trans one_le_htResidueDensity) le_rfl
  exact coupled.trans (mul_le_mul_of_nonneg_right
    (by simpa only [htOrdinaryQ, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat, Rat.cast_natCast]
      using numeric) prob)

/-- The numerical split once the ordinary part and the two conditional defect masses are known. -/
theorem shared_ht_stage_split {X : Type} [Fintype X] (stage : Fin 4)
    (E pass good : X → Prop) (cost : X → ℕ)
    (ordinary : (𝔼 x, if E x ∧ pass x ∧ good x then blockRate BUDGET_SIGN ^ cost x else 0) ≤
      (htOrdinaryQ stage : ℝ) * (𝔼 x, if E x then (1 : ℝ) else 0))
    (hard : ∀ x, E x → blockRate BUDGET_SIGN ^ cost x ≤ (hardPrice stage : ℝ))
    (bad : (𝔼 x, if E x ∧ pass x ∧ ¬ good x then (1 : ℝ) else 0) ≤
      (stageBadQ stage : ℝ) * (𝔼 x, if E x then (1 : ℝ) else 0))
    (fail : (𝔼 x, if E x ∧ ¬ pass x then (1 : ℝ) else 0) ≤
      (htFailureQ stage : ℝ) * (𝔼 x, if E x then (1 : ℝ) else 0)) :
    ((𝔼 x, if E x ∧ pass x then blockRate BUDGET_SIGN ^ cost x else 0) ≤
      (stageA stage : ℝ) * (𝔼 x, if E x then (1 : ℝ) else 0)) ∧
    ((𝔼 x, if E x ∧ ¬ pass x then blockRate BUDGET_SIGN ^ cost x else 0) ≤
      (stageF stage : ℝ) * (𝔼 x, if E x then (1 : ℝ) else 0)) := by
  have hp : (0 : ℝ) ≤ (hardPrice stage : ℝ) := by
    have h : ∀ k : Fin 4, 0 ≤ hardPrice k := by decide +kernel
    exact_mod_cast h stage
  have hA : (stageA stage : ℝ) =
      (htOrdinaryQ stage : ℝ) + (hardPrice stage : ℝ) * (stageBadQ stage : ℝ) := by
    unfold stageA htOrdinaryQ
    push_cast
    rfl
  have hF : (stageF stage : ℝ) = (hardPrice stage : ℝ) * (htFailureQ stage : ℝ) := by
    unfold stageF htFailureQ
    push_cast
    rfl
  rw [hA, hF]
  exact shared_stage_pass_fail E pass good cost _ _ _ _ hp ordinary hard bad fail

/-- A reached endpoint is a failure exactly when it is not a pass. -/
theorem shared_stage_fail_iff_not_pass {D : Finset Query} {α : Type}
    (sk : SecretKey) (top : OracleComp HashSpec α) (m : Message) (i : ℕ)
    (r0 : (D → BitVec 256) → Prop)
    (tree0 : Message → (D → Option (BitVec 256)) → MachineState)
    (mark0 : Message → (D → Option (BitVec 256)) → Mark) (j : Level) (s : Fin 3)
    (Next : ℕ → Ctx D → MachineState → Prop) (g : D → BitVec 256) (n : ℕ) :
    let run := runC sk top m i r0
    let stop := StopC sk m i tree0 mark0 j Next
    let e := Chain.stageEnd run (e0C sk top m i tree0 mark0 s) stop
    let t := e (n + 1) g
    FailC sk m i tree0 mark0 j n t (run g t) ↔
      ¬ PassC sk m i tree0 mark0 j Next n t (run g t) := by
  intro run stop e t
  have witness : ∃ r, e n g ≤ r ∧ stop n r (run g r) :=
    ⟨max CYCLE_LIMIT (e n g), le_max_right _ _,
      Or.inl fun op => (Nat.not_lt_of_ge (le_max_left _ _)) op.1⟩
  have stopAt : stop n t (run g t) := Chain.firstAfter_spec (run := run) witness
  constructor
  · intro failure pass
    exact failure.elim (fun closed => closed pass.1) (fun ready => pass.2.2 ready)
  · intro notPass
    rcases stopAt with closed | next | ready
    · exact Or.inl closed
    · by_cases op : openC t (run g t)
      · by_cases ready : readyC sk m i tree0 mark0 j (run g t).2 (run g t).1.state
        · exact Or.inr ready
        · exact False.elim (notPass ⟨op, next, ready⟩)
      · exact Or.inl op
    · exact Or.inr ready

#print axioms shared_stage_fail_iff_not_pass

#print axioms shared_ht0_ordinary_on_cylinder
#print axioms shared_ht1_ordinary_on_cylinder
#print axioms shared_ht_stage_split

end
end Alias29.U2752.LogCap.Price
