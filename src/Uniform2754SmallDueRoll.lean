import Uniform2754OrdinaryHistoryProbePickBandsBreach
import Uniform2754SmallDueStep
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Duty
open Finset Contacts Paths History2754Arrival
open Partial.Flex.Wide.History2754 Partial.Flex.Wide.History2754.Witness
open Partial.Flex.Wide.History2754.Witness.Discount
open Ordinary2754.Triple.Seam.PhysicalSum.Bands
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000
section
variable {H : Type} [Fintype H] [DecidableEq H]
def positivePart (L : Local H) : Local H := fun i j g => max 0 (L i j g)
def onlyPaid (L : Local H) : Local H := fun i j g => if j then L i true g else 0

theorem chargeKept (u b k : ℕ) (x : Bits 4) (L : Local H) (i j : Bool) (g : H → Status) :
    keepFee u b k (stencil b x) defer (fun _ => L) i j g ≤
      linear u b x defer (positivePart L) i j g := by
  unfold linear advanceFee keepFee jointSum
  apply sum_le_sum
  intro d _
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro l _
  apply sum_le_sum
  intro a _
  apply sum_le_sum
  intro z _
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun _ _ => costPos ..)
  unfold History2754Arrival.kept quoteWord positivePart
  split
  · exact mul_le_mul_of_nonneg_left (le_max_right ..) (nonnegAvg _)
  exact mul_nonneg (nonnegAvg _) (le_max_left ..)

theorem breachEq (u k : ℕ) (b : Fin 11) (d : Fin 4) (C : RowCost H)
    (g : H → Status) (f : Fin 4 → Bool) :
    breach u k b d C 4 g f =
    keepFee u b.val k f defer (fun _ => onlyPaid (keptRoll u k d C (7-(b.val+1)))) false false g := by
  rw [keepFee,←add_sum_erase _ _ (mem_univ ∅),breach,if_pos rfl]
  have zero : paid false ∅ = false := by simp [paid]
  rw [zero]
  symm
  refine (congrArg (· + _) (show _ = (0:ℚ) from ?_)).trans ?_
  · simp [jointSum,History2754Arrival.kept,quoteWord,onlyPaid]
  rw [zero_add]
  apply sum_congr rfl
  intro m hm
  have pay : paid false m = true := by simp [paid,nonempty_iff_ne_empty.mpr (mem_erase.mp hm).1]
  rw [pay]
  rfl
#print axioms breachEq
#print axioms chargeKept
end

variable {H : Type} [Fintype H] [DecidableEq H]
variable {q u k : ℕ} {C : RowCost (Fin q)} {d : Fin 4} {T : Scalar}

def finish (u k : ℕ) (d : Fin 4) (C : RowCost (Fin q)) (T : Scalar) :=
  ∀ i j g w, LegalFits 7 g w → keptRoll u k d C 0 i j g ≤ T i j w

def roll (u q : ℕ) (T : Scalar) : ℕ → Scalar
  | 0 => fun i j w => max 0 (T i j w)
  | a+1 => fun i j w => max 0 (charge u (7-(a+1)) q w i j (roll u q T a))

theorem rollNN (a : ℕ) (i j : Bool) (w : Window) : 0 ≤ roll u q T a i j w := by
  cases a <;> rw [roll] <;> exact le_max_left ..

theorem rollBound (hu : Width u) (terminal : finish u k d C T)
    (a : ℕ) (age : a ≤ 7) (i j : Bool) (g : Fin q → Status) (w : Window)
    (fit : LegalFits (7-a) g w) :
    keptRoll u k d C a i j g ≤ roll u q T a i j w := by
  induction a generalizing i j g w with
  | zero =>
    rw [roll]
    exact (terminal i j g w fit).trans (le_max_right ..)
  | succ a ih =>
    rw [roll,keptRoll]
    refine le_trans ?_ (le_max_right ..)
    refine le_trans (avgMono fun x => chargeKept u (7-(a+1)) k x (keptRoll u k d C a) i j g) ?_
    apply step fit hu (by omega)
    intro m n g' y h
    rw [show 7-(a+1)+1=7-a by omega] at h
    exact max_le (rollNN ..) (ih (by omega) m n g' y h)

def early (u q b : ℕ) (T : Scalar) (w : Window) :=
  charge u b q w false false (fun i j y => if j then roll u q T (7-(b+1)) i true y else 0)

theorem earlyBound (hu : Width u) (terminal : finish u k d C T)
    (b : Fin 11) (age : b.val < 7) (g : Fin q → Status) (w : Window)
    (fit : LegalFits b.val g w) :
    firstLoss u k d C 4 b g ≤ early u q b.val T w := by
  rw [Ordinary2754.Triple.Seam.PhysicalSum.Bands.firstLoss,if_neg (by omega)]
  simp only [breachEq]
  unfold early
  refine le_trans (avgMono fun x => chargeKept u b.val k x
    (onlyPaid (keptRoll u k d C (7-(b.val+1)))) false false g) ?_
  apply step fit hu b.isLt
  intro i j g' y h
  cases j
  · simp [positivePart,onlyPaid]
  change max 0 (keptRoll u k d C _ i true g') ≤ roll u q T _ i true y
  exact max_le (rollNN ..) (rollBound hu terminal _ (by omega) i true g' y
    (by rw [show 7-(7-(b.val+1))=b.val+1 by omega]; exact h))
#print axioms earlyBound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Duty
