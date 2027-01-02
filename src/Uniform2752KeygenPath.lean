import Assembly2752
import HT3FinalKeygen2752
import LeafMarkPlain
import HonestCostTransfer

/-!
Two pieces toward a `KeyEvidence images2752` (docs/reduction/KeyEvidence2752.md).

**The self-run bridge (generic).** `selfRun image k s` is an ideal computation that mirrors
`Riscv.execute` for at most `k` steps and returns the state reached. It stops early at anything
other than an ordinary step or a valid HASH ECALL.
* `selfRun_sim`: the machine simulates its own self-run,
  `SimRun image s (selfRun image k s) k (fun t a _ => a = t)`.
* `selfRun_state`: under any answer function, the self-run returns the state of `execute image k s`.
* `selfRun_of_runs`: a `LeafMark.Runs m h s t i j c` fixes the self-run's answer under `h`:
  `evalWithAnswerFn h (selfRun m.image i s) = t`.

**From a front and tail to the key evidence.** `Front` is the per-branch statement that the
signer writer has to supply (T3 and T4 of the note in one statement). It is a SimRun from the
keygen initial state of some `front` that returns its reached state. On every possible result,
the post gives block and cycle bounds and `TailAt`: a tail SimRun of some tree that ends in
`FinalPath … root 3 rootAux`. The HT3 keygen tails give exactly that tail.
* `local_of_front`: `Keygen.Local images2752 (budgetOf …) (planOf …) sk`, where
  `planOf fronts … := ⟨fun sk => fronts sk >>= tailOf …, (0,0), root⟩` and `tailOf t` is the
  tree chosen by `TailAt t`.
* `keyEvidence`: a full `KeyEvidence images2752 Pair` from `∀ sk, Front`, the step allowance
  `m₁ + m₂ ≤ treeLimit`, `fits`, and `B₁ + B₂ ≤ 395260`. Here `table` is the tree's footprint,
  `covers` is reflexivity, and `cost` follows from the uniform block bound, since the rate is ≥ 1.
-/
set_option autoImplicit false

namespace Alias29.U2752.KeygenPath
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Scheme (hQuery compBlocks)
open Alias29.Contest (footprint extend blockRate blockRate_one)
open Keygen.RootPackets (Pair)
open Alias29.Images.Pk (root)

/-! ### The self-run bridge -/

/-- Follow the machine for at most `k` steps through ordinary steps and valid HASH calls,
then return the state. -/
def selfRun (image : Image) : Nat → MachineState → OracleComp HashSpec MachineState
  | 0, s => pure s
  | k + 1, s =>
    match fetch image s with
    | none => pure s
    | some (.base .ECALL) =>
      if s.getReg .x5 = 0 && hashArgumentsValid s then
        hQuery (hashInput s) >>= fun a => selfRun image k (writeHash s a)
      else pure s
    | some i =>
      match ordinaryStep s i with
      | none => pure s
      | some t => selfRun image k t

private theorem stay (image : Image) (s : MachineState) (k : Nat) :
    SimRun image s (pure s) k (fun t a (_ : ExecCost) => a = t) :=
  (SimRun.of_steps_val s (Steps.refl s)).conseq (Nat.zero_le _)
    (fun _ _ _ h _ => h.2.1.trans h.1.symm)

/-- The machine simulates its own self-run. -/
theorem selfRun_sim (image : Image) :
    ∀ (k : Nat) (s : MachineState),
      SimRun image s (selfRun image k s) k (fun t a (_ : ExecCost) => a = t)
  | 0, s => stay image s 0
  | k + 1, s => by
    simp only [selfRun]
    split
    · exact stay image s _
    · rename_i hf
      split
      · rename_i hc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        refine (SimRun.bind (m₂ := k) (P₂ := fun _ _ _ u b (_ : ExecCost) => b = u)
          (SimRun.of_hash hf hc.1 hc.2 rfl) ?_).conseq (by omega) ?_
        · rintro t a c ⟨rfl, _⟩ _
          exact selfRun_sim image k _
        · rintro u b c ⟨_, _, _, _, _, _, e, _⟩ _
          exact e
      · exact stay image s _
    · rename_i i _ hf
      split
      · exact stay image s _
      · rename_i t hs
        refine (SimRun.steps_then (Steps.step hf hs (Steps.refl t))
          (selfRun_sim image k t)).conseq (by omega) ?_
        rintro u a c ⟨_, e, _⟩ _
        exact e

/-- Under any answer function the self-run returns the state of the execution. -/
theorem selfRun_state (image : Image) (h : Hash) :
    ∀ (k : Nat) (s : MachineState),
      (evalWithAnswerFn h (Riscv.execute image k s)).state = evalWithAnswerFn h (selfRun image k s)
  | 0, s => rfl
  | k + 1, s => by
    simp only [Riscv.execute, selfRun]
    split
    next hf =>
      simp only [hf]
      rfl
    next hf =>
      simp only [hf]
      by_cases hc : (s.getReg .x5 = 0 && hashArgumentsValid s) = true
      · simp only [hc, ite_true, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
        exact selfRun_state image h k _
      · simp only [hc, Bool.false_eq_true, ite_false]
        split <;> rfl
    next i hne hf =>
      simp only [hf]
      split
      all_goals
        rename_i e
        try simp only [e, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
        try first | rfl | exact selfRun_state image h k _

/-- A `Runs` segment fixes the self-run's answer. -/
theorem selfRun_of_runs {m : LeafMark.Mode} {h : Hash} {s t : MachineState} {i j c : Nat}
    (r : LeafMark.Runs m h s t i j c) : evalWithAnswerFn h (selfRun m.image i s) = t := by
  have e := r 0
  rw [Nat.zero_add] at e
  rw [← selfRun_state, e]
  rfl

/-! ### From a front and a tail to the key evidence -/

/-- A tail from `t`: some tree whose run ends in the three root calls. -/
def TailAt (m₂ B₂ X₂ rootAux : Nat) (t : MachineState) : Prop :=
  ∃ tree : OracleComp HashSpec (Option Pair),
    SimRun (images2752.image .keygen) t tree m₂ (fun u x c =>
      c.blocks ≤ B₂ ∧ c.cycles ≤ 130 * c.blocks + X₂ ∧
      Keygen.FinalPath images2752 u (root (x.getD (0, 0))) 3 rootAux)

/-- **The signer writer's statement.** A front from the keygen initial state that returns its
reached state, within its own budget, with a tail at every possible result. -/
def Front (m₁ B₁ X₁ m₂ B₂ X₂ rootAux : Nat) (sk : SecretKey)
    (front : OracleComp HashSpec MachineState) : Prop :=
  SimRun (images2752.image .keygen) (initialState images2752 .keygen sk) front m₁ (fun t a c =>
    a = t ∧ c.blocks ≤ B₁ ∧ c.cycles ≤ 130 * c.blocks + X₁ ∧ TailAt m₂ B₂ X₂ rootAux t)

open Classical in
/-- The chosen tail tree, or `none` where there is no tail. -/
noncomputable def tailOf (m₂ B₂ X₂ rootAux : Nat) (t : MachineState) :
    OracleComp HashSpec (Option Pair) :=
  if ht : TailAt m₂ B₂ X₂ rootAux t then Classical.choose ht else pure none

def budgetOf (B₁ X₁ B₂ X₂ rootAux : Nat) : Keygen.Budget := ⟨0, B₁ + B₂, X₁ + X₂, rootAux⟩

noncomputable def planOf (fronts : SecretKey → OracleComp HashSpec MachineState)
    (m₂ B₂ X₂ rootAux : Nat) : Keygen.Plan Pair :=
  ⟨fun sk => fronts sk >>= tailOf m₂ B₂ X₂ rootAux, (0, 0), root⟩

theorem local_of_front {m₁ B₁ X₁ m₂ B₂ X₂ rootAux : Nat} {sk : SecretKey}
    {fronts : SecretKey → OracleComp HashSpec MachineState}
    (run : Front m₁ B₁ X₁ m₂ B₂ X₂ rootAux sk (fronts sk))
    (hm : m₁ + m₂ ≤ (budgetOf B₁ X₁ B₂ X₂ rootAux).treeLimit) :
    Keygen.Local images2752 (budgetOf B₁ X₁ B₂ X₂ rootAux) (planOf fronts m₂ B₂ X₂ rootAux) sk := by
  refine ⟨initialState images2752 .keygen sk, 0, 0, Steps.refl _, Nat.zero_le _, ?_⟩
  refine (SimRun.bind (P₂ := fun _ _ _ u x c => c.blocks ≤ B₂ ∧ c.cycles ≤ 130 * c.blocks + X₂ ∧
      Keygen.FinalPath images2752 u (root (x.getD (0, 0))) 3 rootAux) run ?_).conseq hm ?_
  · rintro t a c ⟨rfl, _, _, ht⟩ _
    show SimRun _ a (tailOf m₂ B₂ X₂ rootAux a) m₂ _
    rw [tailOf, dif_pos ht]
    exact Classical.choose_spec ht
  · rintro u x c ⟨t, a, c₁, c₂, ⟨_, b1, y1, _⟩, _, ⟨b2, y2, fin⟩, _, rfl⟩ _
    refine ⟨?_, ?_, fin⟩
    · show c₁.blocks + c₂.blocks ≤ B₁ + B₂
      omega
    · show c₁.cycles + c₂.cycles ≤ 130 * (c₁.blocks + c₂.blocks) + (X₁ + X₂)
      omega

/-- **A `KeyEvidence images2752` from a front at every key** and three numeric conditions. -/
noncomputable def keyEvidence {m₁ B₁ X₁ m₂ B₂ X₂ rootAux : Nat}
    (fronts : SecretKey → OracleComp HashSpec MachineState)
    (run : ∀ sk, Front m₁ B₁ X₁ m₂ B₂ X₂ rootAux sk (fronts sk))
    (hm : m₁ + m₂ ≤ (budgetOf B₁ X₁ B₂ X₂ rootAux).treeLimit)
    (fits : (budgetOf B₁ X₁ B₂ X₂ rootAux).bound < CYCLE_LIMIT)
    (hB : B₁ + B₂ ≤ 395260) : KeyEvidence images2752 Pair where
  plan := planOf fronts m₂ B₂ X₂ rootAux
  budget := budgetOf B₁ X₁ B₂ X₂ rootAux
  fits := fits
  path := fun sk => local_of_front (run sk) hm
  table := fun sk => footprint (liftM ((planOf fronts m₂ B₂ X₂ rootAux).tree sk) : OracleComp World _)
  covers := fun _ => Finset.Subset.refl _
  cost := fun sk => by
    have hb : ∀ h : Hash, compBlocks h ((planOf fronts m₂ B₂ X₂ rootAux).tree sk) ≤ 395260 := by
      intro h
      obtain ⟨_, e, l, _⟩ := (local_of_front (run sk) hm).run fits h
      have l' : (evalWithAnswerFn h (images2752.run .keygen sk)).compressions ≤ B₁ + B₂ + 3 := l
      omega
    exact (Finset.expect_le_expect (fun g _ => pow_le_pow_right₀ (blockRate_one _) (hb _))).trans_eq
      (Fintype.expect_const _)

end Alias29.U2752.KeygenPath
