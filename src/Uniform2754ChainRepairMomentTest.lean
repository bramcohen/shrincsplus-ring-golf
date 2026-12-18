import Uniform2754ChainRepairMixLine
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Coins
namespace Visits
open _root_.Uniform2754.Transition (centeredMenu arrivalMenu byRuns byVisits many bucket
   uncovered started charge bucketHit StatePrice)
variable {A K U : Finset (Fin n)} {r : Fin n → Run} {i : Fin n} {f : StatePrice}

def live (i j : ℕ) : ℚ := if j=i then 1 else 0

theorem dotBasis (a i : ℕ) (h : i≤a) (W : StatePrice) (S : Set4) :
    dot a W (basis S (live i))=∑ M : Set4,if S⊆M then W i M else 0 := by
  unfold dot
  rw [sum_eq_single_of_mem i (mem_range.mpr (by omega))]
  · simp [basis,live]
  intro j _ e
  simp [basis,live,e]

theorem momentsUnique (X Y : Set4 → ℚ)
    (h : ∀ S : Set4,(∑ M : Set4,if S⊆M then X M else 0) =
      ∑ M : Set4,if S⊆M then Y M else 0) (S : Set4) : X S=Y S := by
  have e := h S
  rw [←add_sum_erase _ _ (mem_univ S),←add_sum_erase _ (fun M => if S⊆M then Y M else 0) (mem_univ S),
      if_pos (Subset.refl _),if_pos (Subset.refl _)] at e
  have b : (∑ M∈univ.erase S, if S⊆M then X M else 0) =
      ∑ M∈univ.erase S, if S⊆M then Y M else 0 := by
    refine sum_congr rfl fun M m => ?_
    split
    · rename_i g
      have small := card_lt_card (show S ⊂ M from
        ⟨g,fun t => (mem_erase.mp m).1 (Subset.antisymm t g)⟩)
      exact momentsUnique X Y h M
    rfl
  rw [b] at e
  exact add_right_cancel e
termination_by 4-S.card
decreasing_by have bound : M.card≤4 := by simpa using card_le_univ M
              omega

theorem testGrid (x : Option (Fin 11)) (k d : ℕ) (W : StatePrice)
    (h : ∀ i≤k+d,∀ S,ticketPrice x (basis S (live i)) k d =
       ∑ M : Set4,if S⊆M then W i M else 0) (f : StatePrice) :
    ticketPrice x f k d=dot (k+d) W f := by
  rw [ticketDot]
  refine sum_congr rfl fun i hi => ?_
  have e := Nat.le_of_lt_succ (mem_range.mp hi)
  have eq := h i e
  simp_rw [ticketDot,dotBasis _ _ e] at eq
  exact sum_congr rfl fun M _ => congrArg (· * f i M) (momentsUnique _ _ eq M)
#print axioms testGrid

end Visits
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

