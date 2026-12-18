import Uniform2754OutsideTripleExceptionAny
import Uniform2754OutsideTripleExceptionSkip
import Uniform2754OutsideTripleExceptionRight
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
open Finset Contacts Batch Parity
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3700000
set_option maxRecDepth 24000

variable {n : ℕ} {k : Fin 3} {t : ℕ} {r : Ticket} {W : Bucket n → ℚ}

def synthEvent (k : Fin 3) (t : ℕ) (r : Ticket) (F : Finset (Fin n)) (i : Fin n)
    (a : Bucket n) := ClassAt k t r false (a i) ∧ allUsed k t r F a

theorem syntheticOffers (F : Finset (Fin n)) (i : Fin n) (nn : ∀ a,0 ≤ W a)
    (rates : remainingRates k t r W (insert i F)) (ht : t < 44) (hn : n ≤ 28) :
    mass W (fun a => repair t k n a r ∧ synthEvent k t r F i a) ≤
      (1/128 + waive F.card) * mass W (synthEvent k t r F i) := by
  by_cases many : 5 ≤ F.card
  · have pos : 0 ≤ mass W (synthEvent k t r F i) :=
      sum_nonneg fun a _ => ite_nonneg (nn a) le_rfl
    refine le_trans ?_ (le_mul_of_one_le_left pos (by rw [waive,if_pos many]; norm_num))
    unfold mass
    apply sum_le_sum
    intro a _
    split
    · rename_i h
      rw [if_pos h.2]
    exact ite_nonneg (nn a) le_rfl
  rw [waive,if_neg many]
  apply aggregateAny nn rates
  · intro a v same good
    refine ⟨?_,?_⟩
    · rw [same i (mem_insert_self _ _)]
      exact good.1
    intro j hj
    have eq := same j (mem_insert_of_mem hj)
    simpa only [Used,Event.tapes,eq] using good.2 j hj
  intro v U paid pos pin prices
  have nonneg : 0 ≤ ∑ a,U a := sum_nonneg (fun _ _ => pos _)
  by_cases zero : F.card = 0
  · have rate : ExceptRates k t r U i 30 := by
      intro e he
      obtain ⟨p,pn,b,loc⟩ := prices e he
      exact ⟨p,pn,b,fun j ne => loc j (by simp [card_eq_zero.mp zero,ne])⟩
    refine (pinFar pos (pin i (mem_insert_self _ _)) rate paid.1 ht hn).trans ?_
    exact mul_le_mul_of_nonneg_right (by rw [zero];norm_num) nonneg
  let G := insert i F
  let B := G.filter fun j => ClassAt k t r false (v j)
  have sub : B ⊆ G := filter_subset _ _
  have far (j) (h : j ∈ B) : ClassAt k t r false (v j) := (mem_filter.mp h).2
  have near (j) (h : j ∈ G) (out : j ∉ B) : ClassAt k t r true (v j) := by
    have ne : ¬ ClassAt k t r false (v j) := fun q => out (mem_filter.mpr ⟨h,q⟩)
    rcases mem_insert.mp h with eq|mem
    · subst j; exact (ne paid.1).elim
    exact (classify (x:=v j) (usedAlias _ _ (paid.2 j mem))).resolve_right ne
  have length : G.card ≤ F.card+1 := card_insert_le _ _
  by_cases fit : B.card ≤ F.card ∨ (F.card=1 ∧ B.card ≤ 2)
  · exact syntheticSkip G B v pos pin prices sub far near F.card (by omega) (by omega) fit ht hn
  have bnd : B.card ≤ G.card := card_le_card sub
  have eq : B = G := eq_of_subset_of_card_le sub (by omega)
  refine (syntheticRight G v pos pin prices (fun j h => far j (by rw [eq];exact h)) ht hn).trans ?_
  have lo : (2:ℚ) ≤ F.card := by exact_mod_cast (by omega : 2 ≤ F.card)
  exact mul_le_mul_of_nonneg_right (by linarith only [lo]) nonneg

#print axioms syntheticOffers
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
