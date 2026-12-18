import Uniform2754OutsideTripleTierFiber
import Uniform2754OutsideTripleExceptionOffer
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
open Finset Contacts Batch Function Tensor
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000
variable {n : ℕ} {k : Fin 3} {t : ℕ} {r : Ticket} {B : Type} [Fintype B] [DecidableEq B]
    {f : Ticket → B} {ρ Q : ℚ}

theorem exceptFlat (i : Fin n) (W : Bucket n → ℚ) (nn : 0 ≤ ρ)
    (fits : ((n-1:ℕ):ℚ)*ρ ≤ Q/2048)
    (price : ∀ e ∈ tokens, ∀ j, j ≠ i → Local k t r W j e ρ) :
    ExceptRates k t r W i Q := by
  intro e he
  refine ⟨fun j => if j=i then 0 else ρ, fun _ => ite_nonneg le_rfl nn, ?_, ?_⟩
  · rw [←add_sum_erase _ _ (mem_univ i),if_pos rfl,zero_add]
    have d : (∑ j ∈ univ.erase i, if j=i then 0 else ρ) = ∑ _j ∈ univ.erase i, ρ :=
      sum_congr rfl (fun j hj => if_neg (mem_erase.mp hj).1)
    rw [d,
        sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin]
    exact fits
  intro j ne
  simp only [if_neg ne]
  exact price e he j ne

theorem exceptTag (h : OneRate k t r f ρ) (i : Fin n)
    (F : Ticket → (Fin n → B) → ℚ) (pos : ∀ x z, 0 ≤ F x z)
    (nn : 0 ≤ ρ) (fits : ((n-1:ℕ):ℚ)*ρ ≤ Q/2048) :
    ExceptRates k t r (fun a => F (a i) (f ∘ a)) i Q :=
  exceptFlat i _ nn fits (fun _ he j ne => localOther h i j ne F pos he)

theorem exceptTerminal (k : Fin 3) (ht : t ≤ 19) (r : Ticket) (i : Fin n)
    (F : Ticket → (Fin n → Terminal) → ℚ) (pos : ∀ x z, 0 ≤ F x z)
    (hn : n ≤ 28) :
    ExceptRates k t r (fun a => F (a i) (tag k ∘ a)) i 30 := by
  apply exceptTag (terminal k ht r) i F pos (by norm_num)
  have h : ((n-1:ℕ):ℚ) ≤ 27 := by exact_mod_cast (by omega : n-1 ≤ 27)
  linarith only [h]

theorem exceptTicket (k : Fin 3) (ht : t ≤ 34) (r : Ticket) (i : Fin n)
    (F : Ticket → ℚ) (pos : ∀ x, 0 ≤ F x) (hn : n ≤ 28) :
    ExceptRates k t r (fun a => F (a i)) i 30 := by
  refine exceptTag (ticket k ht r) i (fun x _ => F x) (fun _ _ => pos _) (by norm_num) ?_
  have h : ((n-1:ℕ):ℚ) ≤ 27 := by exact_mod_cast (by omega : n-1 ≤ 27)
  linarith only [h]

#print axioms exceptTerminal
#print axioms exceptTicket
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
