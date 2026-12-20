import Uniform2754HighSourceOrderedEventOrdLinkPrefix
import Uniform2754HighSourceOrderedEventOrdLinkCheck

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable (k : Fin 3) {n : ℕ} (R : Fin 11 → Rule) (s : ℕ)

def interval (s d : ℕ) := univ.filter (fun b : Fin 11 => s ≤ b.val ∧ b.val < d)

def accumulated (d : ℕ) (z : Population n) :=
  ∏ b ∈ interval s d, charge k b z (R b)

theorem accumulated_start (z : Population n) : accumulated k R s s z = 1 := by
  have he : interval s s = ∅ := by
    ext b
    simp only [interval,mem_filter,mem_univ,true_and,notMem_empty,iff_false]
    omega
  rw [accumulated,he,prod_empty]

theorem accumulated_next (b : Fin 11) (hs : s ≤ b.val) (z : Population n) :
    accumulated k R s (b.val+1) z = accumulated k R s b.val z * charge k b z (R b) := by
  have he : interval s (b.val+1) = insert b (interval s b.val) := by
    ext i
    simp only [interval,mem_insert,mem_filter,mem_univ,true_and,Fin.ext_iff]
    omega
  have hn : b ∉ interval s b.val := by simp [interval]
  rw [accumulated,he,prod_insert hn,mul_comm]
  rfl

theorem accumulated_known (b : Fin 11) :
    knownAt k b (accumulated k (n := n) R s b.val) := by
  intro z w h
  apply prod_congr rfl
  intro i hi
  have hi' : i < b := (mem_filter.mp hi).2.2
  rw [charge,charge,observed_before k i b hi' z w h]

#print axioms accumulated_known
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
