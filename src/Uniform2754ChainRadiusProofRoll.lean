import Uniform2754ChainRadiusProofShare
import Uniform2754ChainRadiusProofPalette
import Uniform2754SmallDueRoll
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Duty.TaggedTransfer
open Contacts Paths Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2700000
set_option maxRecDepth 16000
variable {q u b : ℕ} {w : Window} {g : Fin q → Status} {p : Pick (Fin q)}

def tariff (u b q : ℕ) (w : Window) (i j : Bool) (F : Scalar) (e l : ℕ) :=
  if w.k+w.x+e+l ≤ q then
    max 0 (sharedTag u b q w i j (fun a => if a then l else e)
      F)
  else 0

def charge (u b q : ℕ) (w : Window) (i j : Bool) (F : Scalar) :=
  row q (RefinedGate.capBase w u b q) (RefinedGate.capCode w u b q) (den u b) (tariff u b q w i j F)

theorem step (h : Tagged b g w) (hu : Width u) (hb : b < 11)
    (i j : Bool) {L : Local (Fin q)} {F : Scalar}
    (next : ∀ i j g w, Tagged (b+1) g w → L i j g ≤ F i j w) :
    avg (fun x => linear u b x defer L i j g) ≤ charge u b q w i j F := by
  have c := RefinedGate.capacity h hu hb
  simp only [Fintype.card_fin] at c
  refine stepBound q _ _ _ _ g u b L i j c ?_ ?_
  · intro p v
    have m := liveLoad h.fit.toFullFits v
    change w.k + w.x + load p false + load p true ≤ q at m
    have r : populationSize w.k (load p) ≤ Fintype.card (Fin q) := by
      rw [Fintype.card_fin,populationSize];omega
    refine le_trans (avgMono fun x => taggedCompress (F:=F) h x i j p v
      (fun i j g _ _ z => next i j g _ z)) ?_
    rw [TaggedTransfer.sharedEq v h r]
    have eq : (fun a : Bool => if a then load p true else load p false) = load p := by
      funext a;cases a <;> rfl
    rw [tariff,if_pos m,eq,Fintype.card_fin]
    exact le_max_right ..
  intro e l
  unfold tariff
  split
  · exact le_max_left ..
  exact le_rfl

#print axioms step
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Duty.TaggedTransfer

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Duty.TaggedTransfer
open Finset Contacts Paths History2754Arrival
open Partial.Flex.Wide.History2754 Partial.Flex.Wide.History2754.Witness
open Partial.Flex.Wide.History2754.Witness.Discount
open Ordinary2754.Triple.Seam.PhysicalSum.Bands
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000
variable {H : Type} [Fintype H] [DecidableEq H]
variable {q u k : ℕ} {C : RowCost (Fin q)} {d : Fin 4} {T : Scalar}

def finish (u k : ℕ) (d : Fin 4) (C : RowCost (Fin q)) (T : Scalar) :=
  ∀ i j g w, Tagged 7 g w → keptRoll u k d C 0 i j g ≤ T i j w

def roll (u q : ℕ) (T : Scalar) : ℕ → Scalar
  | 0 => fun i j w => max 0 (T i j w)
  | a+1 => fun i j w => max 0 (charge u (7-(a+1)) q w i j (roll u q T a))

theorem rollNN (a : ℕ) (i j : Bool) (w : Window) : 0 ≤ roll u q T a i j w := by
  cases a <;> rw [roll] <;> exact le_max_left ..

theorem rollBound (hu : Width u) (terminal : finish u k d C T)
    (a : ℕ) (age : a ≤ 7) (i j : Bool) (g : Fin q → Status) (w : Window)
    (fit : Tagged (7-a) g w) :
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
    (fit : Tagged b.val g w) :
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
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Duty.TaggedTransfer
