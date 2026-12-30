import HeavyFinalLoss2752

/-! Nine directed ceilings. Aggregate degrees into the tail before
rounding. Every price gets its own loss allowance. -/
namespace Uniform2752.Heavy.Final
open Finset
noncomputable section
set_option autoImplicit false

def bucket (d : ℕ) : Fin 9 := ⟨min 8 (d-3),by omega⟩

structure Bill where
  num : ℕ
  den : ℕ
  ticks : ℕ

def valid (b : Bill) : Prop := 0 < b.den ∧ b.num ≤ b.ticks * b.den

instance (b : Bill) : Decidable (valid b) := by unfold valid; infer_instance

def verify (cap : ℕ) (b : Fin 9 → Bill) : Bool :=
  decide ((∀ i, valid (b i)) ∧ (∑ i, (b i).ticks) ≤ cap)

theorem sound {cap : ℕ} {b : Fin 9 → Bill} (h : verify cap b = true)
    (Y : Fin 9 → ℚ) (bound : ∀ i, Y i * (b i).den ≤ (b i).num) :
    (∑ i, Y i) ≤ (cap : ℚ) := by
  unfold verify at h
  obtain ⟨ok,total⟩ := of_decide_eq_true h
  calc
    _ ≤ ∑ i, ((b i).ticks : ℚ) := by
      refine sum_le_sum fun i _ => ?_
      have pos : (0 : ℚ) < (b i).den := by exact_mod_cast (ok i).1
      apply le_of_mul_le_mul_right _ pos
      exact (bound i).trans (by exact_mod_cast (ok i).2)
    _ ≤ _ := by exact_mod_cast total

def groups (ds : Finset ℕ) (K : ℕ → ℚ) (i : Fin 9) :=
  ∑ d ∈ ds.filter (fun d => bucket d = i), K d

theorem regroup (ds : Finset ℕ) (K : ℕ → ℚ) :
    (∑ i, groups ds K i) = ∑ d ∈ ds, K d := by
  simp only [groups,sum_filter]
  rw [sum_comm]
  simp

variable {P : Type} [Fintype P]

def moment (Y : P → ℚ) (K : ℕ → P → ℚ) (top : ℕ → ℚ)
    (W E : ℚ) (d : ℕ) :=
  W * ((∑ p, Y p * K d p) + 2 * E * top d) / 2^256

theorem close (ds : Finset ℕ) (N Y M : P → ℚ) (K : ℕ → P → ℚ)
    (top : ℕ → ℚ) (W E physical : ℚ) (hw : 0 ≤ W)
    (ph : physical ≤ W * ∑ d ∈ ds, ∑ p, M p * K d p)
    (full : ∀ p, 2^256 * M p ≤ N p) (sub : ∀ p, Y p ≤ N p)
    (loss : (∑ p, (N p - Y p)) ≤ 2*E)
    (lo : ∀ d ∈ ds, ∀ p, 0 ≤ K d p) (hi : ∀ d ∈ ds, ∀ p, K d p ≤ top d)
    (pos : ∀ d ∈ ds, 0 ≤ top d) {cap : ℕ} (b : Fin 9 → Bill)
    (eval : ∀ i, groups ds (moment Y K top W E) i * (b i).den ≤ (b i).num)
    (ok : verify cap b = true) : physical ≤ cap := by
  refine ph.trans (le_trans ?_ (sound ok _ eval))
  rw [regroup,mul_sum]
  refine sum_le_sum fun d hd => ?_
  unfold moment
  apply (le_div_iff₀ (by norm_num : (0 : ℚ) < 2^256)).mpr
  rw [mul_assoc,mul_comm _ ((2 : ℚ)^256)]
  exact mul_le_mul_of_nonneg_left
    (price_loss N Y M _ _ _ full sub loss (lo d hd) (hi d hd) (pos d hd)) hw

#print axioms sound
#print axioms regroup
#print axioms close
end
end Uniform2752.Heavy.Final
