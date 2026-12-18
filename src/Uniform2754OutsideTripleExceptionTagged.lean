import Uniform2754OutsideTripleExceptionCenter
import Uniform2754OutsideTripleTierFiber
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
open Finset Contacts Batch Function Tensor
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000

variable {n : ℕ} {k : Fin 3} {t : ℕ} {r : Ticket} {i : Fin n}
  {W : Bucket n → ℚ} {B : Type} [Fintype B] [DecidableEq B]
  {f : Ticket → B} {ρ Q : ℚ}

/-- Only eligible labels must be integrated at the given tag resolution.
The entire tickets for all other labels can appear in the weight. -/
theorem taggedExcept (one : OneRate k t r f ρ) (pos : 0 ≤ ρ)
    (eligible : Token → Finset (Fin n))
    (size : ∀ e ∈ tokens, ((eligible e).card:ℚ)*ρ ≤ Q/2048)
    (centered : ∀ e ∈ tokens, ∀ j, j ≠ i → j ∉ eligible e →
      ∀ a, W a ≠ 0 → centeredFor k t r e (a j))
    (free : ∀ e ∈ tokens, ∀ j ∈ eligible e, j ≠ i → ∀ a : Bucket n,
      ∃ F : B → ℚ, (∀ z,0 ≤ F z) ∧ ∀ x, W (update a j x) = F (f x)) :
    ExceptRates k t r W i Q := by
  apply centerExclude eligible centered
  intro e he
  refine ⟨fun _ => ρ,fun _ => pos,?_,?_⟩
  · rw [sum_const,nsmul_eq_mul]
    exact size e he
  intro j hj ne a
  obtain ⟨F,nn,h⟩ := free e he j hj ne a
  have bound := localOther one i j ne (fun _ z => F (z j)) (fun _ _ => nn _) he a
  simp only [comp_apply,update_self] at bound
  simp only [h]
  exact bound

/-- The center set S can be fixed with arbitrary subsequent trajectories.
Require the center hypothesis as a support condition on the weights. -/
theorem centersTerminal (ht : t ≤ 19) (S : Finset (Fin n))
    (size : ((univ \ insert i S).card:ℚ)*(2050/2048) ≤ Q)
    (fixed : ∀ j ∈ S, ∀ a,W a ≠ 0 →
      (Event.path k (a j)).site (t+1) = (Event.path k r).site (t+1))
    (free : ∀ j, j ≠ i → j ∉ S → ∀ a : Bucket n,
      ∃ F : Terminal → ℚ, (∀ z,0 ≤ F z) ∧ ∀ x,W (update a j x) = F (tag k x)) :
    ExceptRates k t r W i Q := by
  refine taggedExcept (terminal k ht r) (by norm_num) (fun _ => univ \ insert i S) ?_ ?_ ?_
  · intro e he
    linarith only [size]
  · intro e he j ne out a wa
    have mem : j ∈ S := by simpa [ne] using out
    have u := ((mem_tokens _).mp he).1
    exact ⟨t+1,le_rfl,by omega,fixed j mem a wa⟩
  intro e he j hj ne a
  exact free j ne (fun h => (mem_sdiff.mp hj).2 (mem_insert_of_mem h)) a

#print axioms centersTerminal
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
