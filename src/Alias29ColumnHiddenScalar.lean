import Alias29ColumnHiddenLift
import Alias29ColumnSignal
namespace Short2755.Primary.RootGame.Alias29.External.Stopped
open Windows RateAudit Counter92
open OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open _root_.Alias29.TableRun
open Projection
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 5200
def trivialLaw : Law Unit := ⟨fun _ => 1,fun _ => zero_le_one,by simp⟩
theorem trivialEV (f : Unit → ℚ) : trivialLaw.ev f = f () := by simp [Law.ev,trivialLaw]
variable (x : ℚ) (lo : floorQ ≤ x) (hi : x ≤ 1)
include lo hi in
theorem decay : 0 ≤ 1-(x-floorQ) ∧ 1-(x-floorQ) ≤ 1 := by
  have h : 0 ≤ floorQ := by decide +kernel
  constructor <;> linarith
def idealFrame (lo : floorQ ≤ x) (hi : x ≤ 1) (i : ℕ) : Frame Unit where
  alarm _ := floorQ*i
  surv _ := (1-(x-floorQ))^i
  interval _ := ⟨pow_nonneg (decay x lo hi).1 _,pow_le_one₀ (decay x lo hi).1 (decay x lo hi).2⟩
def idealHistory (lo : floorQ ≤ x) (hi : x ≤ 1) (q : ℕ) : History trivialLaw x q where
  frame := idealFrame x lo hi
  initial := by rw [trivialEV]; simp [idealFrame]
  clean := by rw [trivialEV]; simp [idealFrame]
  step i _ := {
    g := fun _ => floorQ
    h := fun _ => x-floorQ
    hidden := fun _ => le_rfl
    total := fun _ => by linarith
    guesses := by simp only [trivialEV,idealFrame,Nat.cast_add,Nat.cast_one]; apply le_of_eq; ring
    outputs := by simp only [trivialEV,idealFrame,pow_succ]; apply le_of_eq; ring }
def directWitness (lo : floorQ ≤ x) (hi : x ≤ 1) (q : ℕ) (a : ℝ≥0∞)
    (e : a ≤ ENNReal.ofReal (Stopped.cost x q:ℝ)) : Witness x q a where
  S := Unit
  finite := inferInstance
  law := trivialLaw
  hist := idealHistory x lo hi q
  reward _ := Stopped.cost x q
  covers := by rw [trivialEV];exact e
  terminal _ := le_rfl
include lo hi in
theorem assignFloor (q n : ℕ) (h : n ≤ q) : Stopped.cost x (q-n) + floorQ*n ≤ Stopped.cost x q := by
  have e := pow_le_pow_of_le_one (decay x lo hi).1 (decay x lo hi).2 (Nat.sub_le q n)
  unfold Stopped.cost
  rw [Nat.cast_sub h]
  linarith
#check rates
#print config
#check otherStep_phi_le
#check runO
#print axioms directWitness
#print axioms assignFloor
end
end Short2755.Primary.RootGame.Alias29.External.Stopped
