import Uniform2754OutsideTripleTierRates
import Uniform2754OutsideTripleExceptionDense
import Uniform2754OutsideTripleFive
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
open Finset Contacts Batch Function Tensor
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000

variable {n : ℕ} {k : Fin 3} {t : ℕ} {r : Ticket} {W : Bucket n → ℚ}

def remainingRates (k : Fin 3) (t : ℕ) (r : Ticket) (W : Bucket n → ℚ) (F : Finset (Fin n)) :=
  ∀ e ∈ tokens, ∃ p : Fin n → ℚ, (∀ j,0 ≤ p j) ∧ (∑ j,p j) ≤ 30/2048 ∧
    ∀ j, j ∉ F → Local k t r W j e (p j)

def allUsed (k : Fin 3) (t : ℕ) (r : Ticket) (F : Finset (Fin n)) (a : Bucket n) :=
  ∀ i ∈ F, Used (Event.tapes k a) (Event.path k r) (t+1) i

theorem zeroUsed (nn : ∀ a,0 ≤ W a) (rates : remainingRates k t r W ∅)
    (ht : t < 44) (hn : n ≤ 28) :
    mass W (fun a => repair t k n a r) ≤ (678/1000000) * ∑ a,W a := by
  have A (e) (he : e ∈ tokens) : affordable k t r W e := by
    obtain ⟨p,pos,b,loc⟩ := rates e he
    exact ⟨p,pos,b,fun j => loc j (notMem_empty _)⟩
  let P : Budget k t r W := ⟨fun L => mass W (realizes k t r L),fun _ => le_rfl,
    fun ok e he => poolRow nn ok (A e he)⟩
  rw [←emptyHistory k t r W]
  exact conditional nn P ht hn

theorem ticketFamily {B : Type} [Fintype B] [DecidableEq B]
    {f : Ticket → B} {ρ : ℚ} (one : OneRate k t r f ρ)
    (nn : 0 ≤ ρ) (budget : (n:ℚ)*ρ ≤ 30/2048) (F : Finset (Fin n))
    (h : ∀ j, j ∉ F → ∀ a : Bucket n, ∃ g : B → ℚ, (∀ b,0 ≤ g b) ∧
      ∀ x, W (update a j x) = g (f x)) :
    remainingRates k t r W F := by
  intro e he
  refine ⟨fun _ => ρ,fun _ => nn,?_,?_⟩
  · simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using budget
  intro j hj a
  obtain ⟨g,pos,eq⟩ := h j hj a
  simp only [eq]
  have z := localOther one (0 : Fin 2) 1 (by decide)
    (fun _ y => g (y 1)) (fun _ _ => pos _) he (fun _ => r)
  simp only [comp_apply,update_self] at z
  exact z

theorem taggedFamily (k : Fin 3) (r : Ticket) (F : Finset (Fin n)) (ht : t ≤ 19) (hn : n ≤ 28)
    (G : (↥F → Ticket) → (Fin n → Terminal) → ℚ) (nn : ∀ a z,0 ≤ G a z) :
    remainingRates k t r (fun a => G (fun l => a l.val) (tag k ∘ a)) F := by
  refine ticketFamily (terminal k ht r) (by norm_num) ?_ F ?_
  · have b : (n:ℚ) ≤ 28 := by exact_mod_cast hn
    linarith only [b]
  intro j hj a
  refine ⟨fun z => G (fun l => a l.val) (update (tag k ∘ a) j z),fun _ => nn _ _,?_⟩
  intro x
  have stable : (fun l : ↥F => update a j x l.val) = (fun l => a l.val) := by
    funext l
    exact update_of_ne (show l.val ≠ j from fun e => hj (e ▸ l.property)) _ _
  have eq : tag k ∘ update a j x = update (tag k ∘ a) j (tag k x) := by
    funext l
    by_cases b : l=j
    · subst l; simp
    simp [update_of_ne b]
  rw [stable,eq]

#print axioms zeroUsed
#print axioms taggedFamily
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
