import Uniform2754OutsideTripleRepairIID
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
open Finset Contacts Batch Tensor Returns
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000

private theorem atomic {X : Type} [Fintype X] (P : X → Prop) :
    (avg fun x => Masks.ind (P x)) = ((univ.filter P).card : ℚ) / Fintype.card X := by
  unfold avg Masks.ind
  rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]

private theorem single (k : Fin 3) (t : ℕ) (r : Ticket) (e : Token) (x y : Ticket)
    (a : At k t r e x) (b : At k t r e y) :
    (Event.path k x).site (t+1+e.1) = (Event.path k y).site (t+1+e.1) :=
  FrameOf.siteUnique a.2.2 b.2.2

private theorem singleCap (k : Fin 3) (t : ℕ) (r : Ticket) (e : Token)
    (hi : t+1+e.1 ≤ 44) (S : Finset Ticket) (loc : ∀ x ∈ S, At k t r e x) :
    (S.card:ℚ) ≤ siteBudget k (t+1+e.1) := by
  have a := ticket_site k hi S (fun x hx y hy =>
    single k t r e x y (loc x hx) (loc y hy))
  exact sparseCount a

private theorem filtered {X : Type} [Fintype X] (P : X → Prop) (m : ℚ)
    (h : ∀ S : Finset X, (∀ x ∈ S, P x) → (S.card:ℚ) ≤ m) :
    (avg fun x => Masks.ind (P x)) ≤ m / Fintype.card X := by
  rw [atomic]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact h _ (fun x hx => (mem_filter.mp hx).2)

theorem ticket (k : Fin 3) {t : ℕ} (ht : t ≤ 34) (r : Ticket) :
    OneRate k t r (fun _ => ()) (1/2048) := by
  intro e h z
  unfold massAt
  have lo := ((mem_tokens _).mp h).1
  have hi : t+1+e.1 ≤ 44 := by omega
  cases z
  simp only [if_true,avgConst,mul_one]
  by_cases age : 6 ≤ k.val+t+e.1
  · have rate := flat k ⟨t+1+e.1,by omega⟩ (by dsimp;omega)
    apply le_trans _ rate
    change _ ≤ marginal k (t+1+e.1)
    rw [←marginal_eq]
    exact filtered _ _ (singleCap k t r e hi)
  have no (x : Ticket) : ¬ At k t r e x := fun a => age a.2.1
  simp [Masks.ind,no,avgConst]
  <;> norm_num

variable {n : ℕ}

theorem freeRepair (k : Fin 3) (r : Ticket) {t : ℕ} (ht : t ≤ 34) (hn : n ≤ 28) :
    avg (fun a : Bucket n => Masks.ind (repair t k n a r)) ≤ 678/1000000 := by
  have h := weighted (ticket k ht r) (fun _ => 1) (fun _ => zero_le_one)
    hn (by omega) (by norm_num) (by exact_mod_cast (show (n:ℚ)*(1/2048) ≤ 30/2048 by
      have e : (n:ℚ) ≤ 28 := by exact_mod_cast hn
      linarith))
  simp only [mass,sum_const,card_univ,nsmul_eq_mul,mul_one] at h
  unfold avg Masks.ind
  exact (div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)).mpr h

#print axioms freeRepair
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
