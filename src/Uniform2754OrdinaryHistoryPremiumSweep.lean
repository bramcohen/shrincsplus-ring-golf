import Uniform2754OrdinaryHistoryPremiumJoint
import Uniform2754OrdinaryHistoryArrivalLift
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.History2754Arrival
open Contacts Paths Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 13000
variable {H X : Type} [Fintype H] [DecidableEq H] {p : X → Path} {u b k : ℕ} {key : X → Fin u}
    {w : Path} {Z : H → Finset X} {M : H → ℚ} {g : H → Status} {z B : ℚ}

theorem cheapSweep (un : unique g) (hu : Width u) (old : ∀ j,History p key w (Z j) b (M j) (g j))
    (hq : Fintype.card H ≤ 28) (hB : 0 ≤ B) (f : Fin 4 → Bool) (mark : Marks H)
    (Q : Quotes H) (i s : Bool) (cap : ∀ l h v,Q (b+1) l h v ≤ B) (hz : 1 ≤ z) :
    advanceFee u b f mark Q i s g ≤ keepFee u b k f mark Q i s g +
      B*(((1+z/128)^28 * 64)/z^k)*((49/256:ℚ)^i.toNat*((1+49/256:ℚ)^3*2)) := by
  unfold advanceFee keepFee
  have h (d : Mask) := (cheapCut (k:=k) (m:=needMask i d) un hu old hz hB f mark
    (quoteBound (g:=g) (b:=b) hB d mark (cap (pending d) (paid s d)))).trans
      (add_le_add le_rfl (cheap28 hq hz hB))
  apply le_trans (sum_le_sum (s:=univ) (fun d _ => h d))
  rw [sum_add_distrib,←mul_sum,needPower]

#print axioms cheapSweep

end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.History2754Arrival
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.History2754Arrival
open Contacts Paths Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 13000
variable {H : Type} [Fintype H] [DecidableEq H] {u b : ℕ} {g : H → Status}
    {F G : Paired.Local H} {B z : ℚ}

theorem cheapMono (un : unique g) (k : ℕ) (h : domain b g) (f : Fin 4 → Bool) (i s : Bool)
    (le : ∀ l o v,domain (b+1) v → unique v → F l o v ≤ G l o v) :
    keepFee u b k f defer (safeNext b F) i s g ≤
    keepFee u b k f defer (fun _ => G) i s g := by
  unfold keepFee
  apply sum_le_sum
  intro d _
  apply div_le_div_of_nonneg_right _ (by positivity)
  unfold jointSum
  refine sum_le_sum fun a _ => sum_le_sum fun e _ => sum_le_sum fun t _ => ?_
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun _ _ => costPos ..)
  unfold kept
  split
  · simp only [quoteWord,safeNext,if_pos (next h e)]
    exact mul_le_mul_of_nonneg_left (le _ _ _ (next h e) (retainUnique h un e)) (nonnegAvg _)
  exact le_rfl

def cheapMultiplier (z : ℚ) (k : ℕ) := ((1+z/128)^28 * 64)/z^k*((1+49/256:ℚ)^3*2)

theorem cheapStep (un : unique g) (k : ℕ) (hz : 1 ≤ z)
    (hu : Width u) (hq : Fintype.card H ≤ 28) (h : domain b g)
    (f : Bits 4) (i s : Bool) (hB : 0 ≤ B)
    (cap : ∀ l o v,domain (b+1) v → F l o v ≤ B)
    (le : ∀ l o v,domain (b+1) v → unique v → F l o v ≤ G l o v) :
    linear u b f defer F i s g ≤
      keepFee u b k (stencil b f) defer (fun _ => G) i s g + B*cheapMultiplier z k := by
  have r (l o v) : safeNext b F (b+1) l o v ≤ B := by
    unfold safeNext
    split
    · exact cap _ _ _ (by assumption)
    exact hB
  rw [linear,restrictFee h]
  apply (cheapSweep (k:=k) un hu (fun j => empty u b (h j)) hq hB _ _ _ _ _ r hz).trans
  apply add_le_add (cheapMono un _ h _ _ _ le)
  have nz : 0 < z := by linarith
  unfold cheapMultiplier
  rw [←mul_assoc B]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  cases i <;> norm_num

#print axioms cheapStep

end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.History2754Arrival
