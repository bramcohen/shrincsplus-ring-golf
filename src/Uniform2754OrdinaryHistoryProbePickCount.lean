import Uniform2754OrdinaryHistoryProbeOwnerFiber
import Uniform2754OrdinaryHistoryDraws
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.Assignment
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754
open Reentry.Partial.Flex.Wide.History2754.Draws
variable {H : Type} [Fintype H] [DecidableEq H]

theorem unordered (n : ℕ) (f : Finset H → ℚ) :
    (∑ v : Fin n ↪ H,f (univ.image v)) =
      (n.factorial:ℚ) * ∑ V ∈ powersetCard n (univ : Finset H),f V := by
  have rows0 : rows (univ : Finset (Fin n)) Empty Empty H Empty 0=univ := by
    apply eq_univ_of_forall
    intro x
    refine mem_filter.mpr ⟨mem_univ _,fun _ _ _ => mem_univ _,?_⟩
    exact Nat.eq_zero_of_le_zero (by simpa using card_le_univ (whereShared x))
  have s (x : Owners (Fin n) Empty Empty H Empty) : support x=univ.image x.1 := by
    rw [support,show (univ : Finset Empty)=∅ from eq_empty_of_forall_notMem (fun i => nomatch i)]
    simp
  have h := weighted (univ : Finset (Fin n)) Empty Empty Empty 0 f
  simp only [rows0,s,Fintype.sum_prod_type,sum_const,card_univ,nsmul_eq_mul,
    Fintype.card_embedding_eq,Fintype.card_empty,Fintype.card_fin,Nat.descFactorial_zero,
    Fintype.card_prod,Nat.choose_zero_right,Nat.cast_one,one_mul,mul_one,Nat.sub_zero,add_zero] at h
  exact h

theorem picked (S : Finset H) (n : ℕ) (f : Finset H → ℚ) :
    (∑ V ∈ powersetCard n S,f V) =
      (∑ v : Fin n ↪ H,if univ.image v ⊆ S then f (univ.image v) else 0) / n.factorial := by
  rw [unordered n (fun V : Finset H => if V ⊆ S then f V else 0),←sum_filter]
  have eq : (powersetCard n (univ : Finset H)).filter (fun V => V ⊆ S)=powersetCard n S := by
    ext V
    rw [mem_filter,mem_powersetCard,mem_powersetCard]
    simp [and_comm]
  rw [eq,mul_comm, mul_div_cancel_right₀ _ (by positivity)]

theorem splitSets (S : Finset H) (c : ℕ) (f : Finset H → ℚ) :
    (∑ V ∈ S.powerset.filter (fun V => V.card ≤ c),f V) =
    ∑ n ∈ range (c+1),
      (∑ v : Fin n ↪ H,if univ.image v ⊆ S then f (univ.image v) else 0) / n.factorial := by
  have h : ∀ V ∈ S.powerset.filter (fun V => V.card ≤ c),V.card ∈ range (c+1) :=
    fun _ hv => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hv).2)
  rw [←sum_fiberwise_of_maps_to h]
  apply sum_congr rfl
  intro n hn
  rw [←picked]
  apply sum_congr _ (fun _ _ => rfl)
  ext V
  rw [mem_filter,mem_filter,mem_powerset,mem_powersetCard]
  have : n≤c := Nat.le_of_lt_succ (mem_range.mp hn)
  grind

#print axioms splitSets
end Seam.Assignment
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
