import Uniform2752NonceReverse

/-! Word distributions pushed through the earlier rows. See NonceCount2752.md. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
set_option exponentiation.threshold 5000

namespace Backward
variable {Z T : Type} [Fintype Z] [DecidableEq T] {k n : ℕ}
    (b : Backward Z T k) (z : Z)

def run : ℕ → Alphabet → Alphabet
  | 0,a => a
  | i+1,a => run i (project (b.read i z a))

theorem runEq (y : Alphabet) (i : ℕ) (a : Alphabet) :
    b.run z i a = y ↔ a ∈ b.pre y i z := by
  induction i generalizing a with
  | zero => simp [run,pre]
  | succ i ih => simp only [run,pre,pull,mem_filter,mem_univ,true_and,ih]

def input (e : Alphabet ↪ Fin n) (a : Word) := e (b.run z k (project a))

theorem inputEq (x : Z) (same : ∀ i < k, b.read i z = b.read i x) (e : Alphabet ↪ Fin n) :
    b.input z e = b.input x e := by
  have eq : ∀ i ≤ k, b.run z i = b.run x i := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih =>
      intro hi
      funext a
      rw [run,run,ih (by omega),same i hi]
  funext a
  simp only [input,eq k le_rfl]

theorem pushLight (e : Alphabet ↪ Fin n) (small : ∀ y, ¬ b.heavy y z) :
    Light (law (b.input z e)) := by
  refine ⟨lawTotal _,fun j => ⟨lawNonneg _ _,?_⟩⟩
  have pos : (0 : ℝ) < Fintype.card Word := by norm_num [Word,Fintype.card_bitVec]
  unfold law
  rw [div_le_iff₀ pos]
  by_cases ex : ∃ y, e y = j
  · obtain ⟨y,rfl⟩ := ex
    have s : ((b.pre y k z).card : ℝ) ≤ 2^20 := by
      exact_mod_cast (show (b.pre y k z).card ≤ 2^20 from le_of_not_gt (small y))
    have eq : (fun a => b.input z e a = e y) =
        (fun a => project a ∈ b.pre y k z) := by
      funext a
      exact propext (e.injective.eq_iff.trans (b.runEq z y k (project a)))
    rw [eq,mul_comm ((2:ℝ)^20 * fee)]
    refine (wordMass _).trans (mul_le_mul_of_nonneg_left ?_ pos.le)
    exact mul_le_mul s atomFee (by unfold atom; positivity) (by positivity)
  · have empty : univ.filter (fun a => b.input z e a = j) = ∅ := by
      ext a
      simp [show b.input z e a ≠ j from fun h => ex ⟨_,h⟩]
    rw [empty,card_empty,Nat.cast_zero]
    unfold fee
    positivity

#print axioms runEq
#print axioms inputEq
#print axioms pushLight
end Backward
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
