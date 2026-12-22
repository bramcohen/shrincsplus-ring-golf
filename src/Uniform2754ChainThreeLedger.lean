import Uniform2754ChainThreeQuota
import Uniform2754ChainThreePrefix
import Uniform2754OrdinaryGapLimits
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Three
open Finset Contacts Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 28000
set_option Elab.async false

open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Grant

def cubic (j : Fin 44) : Prop := j.val ∈ ([19,23,25,26,27] : List ℕ)

def roles (i : Fin 25) : Fin 3 ↪ Fin (i.val+4) := Fin.castLEEmb (by omega)

def plain {n : ℕ} {k : Fin 3} (j : Fin 44) (hj : j.val ≤ 27)
    (g : Fin 3 ↪ Fin n) : GrantFee n k :=
  fun s a r p => Masks.ind (pins j.val k (recover j hj g s a r p) r (s,g))

def routeFee (i : Fin 25) (j : Fin 44) (k : Fin 3) (hj : j.val ≤ 27) :
    GrantFee (i.val+4) k :=
  let g := roles i
  if cubic j then plain j hj g else
    selected j g (terms (i.val+4) (Ordinary2754.cap (i.val+4)) j hj g)

/-- The route depends only on the date. All named assignments, auxiliary
directions and possible second witnesses are charged within that route. -/
def source (i : Fin 25) (j : Fin 44) (k : Fin 3) (hj : j.val ≤ 27) : ℚ :=
  ((i.val+4).descFactorial 3 : ℚ) * ∑ s, bill k (routeFee i j k hj s)

theorem priced (i : Fin 25) (j : Fin 44) (k : Fin 3) (hj : j.val ≤ 27) :
    tripleRows j k (interiorLoad i) ≤ source i j k hj := by
  change occurrenceCost (shape j.val 3) k (i.val+4) ≤ _
  unfold source
  by_cases c : cubic j
  · simp only [routeFee, if_pos c]
    apply shapeGrant j hj (roles i)
    intro s a r x y
    rw [plain,recover,Equiv.symm_apply_apply]
  simp only [routeFee, if_neg c]
  exact quota j hj (roles i) le_rfl (Ordinary2754.forecast (i.val+4) (by omega) (by omega)).limits

theorem costBound (i : Fin 25) (j : Fin 44) (k : Fin 3) (hj : j.val ≤ 27) :
    paid i j k ≤ weight i k * source i j k hj := by
  apply mul_le_mul_of_nonneg_left (priced i j k hj)
  unfold weight Load.commonPrice Load.common
  positivity

#print axioms costBound

/-- Only positive overruns need to be covered by the shared allowance. -/
def excess (i : Fin 25) (j : Fin 44) (k : Fin 3) : ℚ :=
  if h : active j k then max 0 (weight i k * source i j k h.1.2 - tripleCell i j k)
  else 0

theorem assemble
    (cost : ∀ i, (∑ j, ∑ k, excess i j k) ≤
      (reserveTicks i : ℚ)/2^32 + ∑ k, debit i k) :
    totalCost tripleRows ≤ (Prices.targets exactRows).three := by
  refine aggregate ⟨excess,?_,?_,cost⟩
  · intro i j k a
    rw [excess,dif_pos a]
    exact (costBound i j k a.1.2).trans (by rw [add_comm (tripleCell i j k)]; exact sub_le_iff_le_add.mp (le_max_right _ _))
  intro i j k
  unfold excess
  split
  · exact le_max_left _ _
  exact le_rfl

#print axioms assemble

end Grant
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Three
