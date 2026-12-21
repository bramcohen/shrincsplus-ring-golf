import Uniform2754ChainLateProofDpSubsets
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.CensusDp
open Finset
noncomputable section
variable {I : Type} [DecidableEq I] {A B : ℕ → Finset I} {t : ℕ}

theorem prefix_words (eq : ∀ u < t, A u = B u) (b : ℕ) :
    wordAt A b t = wordAt B b t ∧ tracked A b t = tracked B b t := by
  induction t with
  | zero => exact ⟨funext fun _ => rfl,rfl⟩
  | succ t ih =>
    obtain ⟨w,m⟩ := ih (fun u hu => eq u (by omega))
    constructor
    · funext i
      rw [wordAt,wordAt,eq t (Nat.lt_succ_self t),w]
    · rw [tracked,tracked,eq t (Nat.lt_succ_self t),m]

theorem prefix_lists (eq : ∀ u < t, A u = B u) (b : ℕ) (C : Finset I) :
    liveList A b t C = liveList B b t C ∧ deadList A b t C = deadList B b t C := by
  obtain ⟨w,m⟩ := prefix_words eq b
  simp only [liveList,deadList,w,m,and_self]

theorem prefix_evaluate {n : ℕ} {X Y : ℕ → Finset (Fin n)} (eq : ∀ u < t, X u = Y u)
    (j : ℕ) (coarse : Bool) (price : List ℕ → List ℕ → ℕ → Bool → ℚ)
    (cont : Hist → ℚ) (h : Hist) (C S : Finset (Fin n)) :
    evaluateSet j t coarse price cont h X C S = evaluateSet j t coarse price cont h Y C S := by
  obtain ⟨w,m⟩ := prefix_words eq (t/4)
  funext o
  simp only [evaluateSet,resultMasks,deadList,w,m]

#print axioms prefix_evaluate
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.CensusDp
