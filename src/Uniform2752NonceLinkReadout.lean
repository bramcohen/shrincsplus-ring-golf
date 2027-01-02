import Uniform2752ReaderPopulationPair
import ReaderInstalledWalkGates2752

/-! NonceLinkReadout2752. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open ShrincsGolf Finset
open Short2755.Windows (floorQ)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 10000
set_option maxRecDepth 16000
namespace LinkReadout
variable {N : ℕ}

def words (n : ℕ) : Tp n ≃ Words n where
  toFun d i := (d i).toFin
  invFun d i := BitVec.ofFin (d i)
  left_inv _ := rfl
  right_inv _ := rfl

def InOrder (event : Words N → Prop) (rate : ℚ) : Prop :=
  ∃ earlier : Words N → Prop,
    (ReadAfter (fun _ => True) earlier (floorQ^2) ∧ ReadAfter earlier event rate) ∨
    (ReadAfter (fun _ => True) earlier rate ∧ ReadAfter earlier event (floorQ^2))

structure Path (L : Tp N → Prop) where
  first : Fin N → Words N → Prop
  two : Fin N → Fin N → Words N → Prop
  three : Fin N → Fin N → Fin 3 → Words N → Prop
  cover : ∀ d, L d → (∃ i, first i (words N d)) ∨
    ∃ v u, v < u ∧ (two v u (words N d) ∨ ∃ j, three v u j (words N d))
  single : ∀ i, ReadAfter (fun _ => True) (first i) (floorQ^2)
  double : ∀ v u, v < u → InOrder (two v u) h2_2752
  triple : ∀ v u, v < u → ∀ j, InOrder (three v u j) h3_2752

variable {L : Tp N → Prop} (p : Path L)

def Path.nonterm (i : Fin N) (d : Tp N) := p.first i (words N d)

def Path.pairEvent (v u : Fin N) (d : Tp N) :=
  p.two v u (words N d) ∨ ∃ j, p.three v u j (words N d)

theorem Path.nonterm_bound (i : Fin N) :
    (∑ d, ind (p.nonterm i d)) ≤ floorQ^2 * (Fintype.card (Tp N) : ℚ) := by
  have eq := Equiv.sum_comp (words N) (fun t => ind (p.first i t))
  unfold Path.nonterm
  rw [eq,Fintype.card_congr (words N),mul_comm]
  exact first_bound (p.single i) (sq_nonneg _)

theorem union_ind (P : Prop) (Q : Fin 3 → Prop) :
    ind (P ∨ ∃ j, Q j) ≤ ind P + ∑ j, ind (Q j) := by
  have h : 0 ≤ ∑ j, ind (Q j) := sum_nonneg fun j _ => ind_nn _
  by_cases e : P ∨ ∃ j, Q j
  · rw [show ind (P ∨ ∃ j, Q j) = 1 by simp [ind,e]]
    rcases e with hp | ⟨j,hj⟩
    · refine le_trans ?_ (le_add_of_nonneg_right h)
      simp [ind,hp]
    · refine le_trans ?_ (le_add_of_nonneg_left (ind_nn _))
      refine le_trans ?_ (single_le_sum (f := fun j => ind (Q j)) (fun _ _ => ind_nn _) (mem_univ j))
      simp [ind,hj]
  · rw [show ind (P ∨ ∃ j, Q j) = 0 by simp [ind,e]]
    exact add_nonneg (ind_nn _) h

#print axioms Path.nonterm_bound
#print axioms union_ind
end LinkReadout
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
