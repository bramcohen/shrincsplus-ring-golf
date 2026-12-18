import Uniform2754ChainRepairGapPairsPaid
import Uniform2754ChainRepairGapRootPaid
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


namespace Forest
variable {i : Fin 63}

def rootM (k : Fin 3) (n h : ℕ) := 2*initialRate topHist 8 (Event.width k) n h (degreeScale k.val 1)

theorem rootMnn (k : Fin 3) (n h : ℕ) : 0 ≤ rootM k n h := by
  have z : 1 ≤ degreeScale k.val 1 := le_max_left ..
  unfold rootM initialRate
  positivity

theorem pairedRoot (lo : 29 ≤ n) (hi : n ≤ 73) (w : WindowPlan 0 i) (hw : w.depth ≤ 11)
    (R : ℕ) {p : ℚ} (np : 0 ≤ p) (check : Plan.residualTest n 0 w R p)
    (J : Finset Layout) (W : Layout → ℚ)
    (sub : let F := coarse k (by omega : 0<n) (by decide : 0<26) w hw
           ∀ z,key F z∈J)
    (price : let F := coarse k (by omega : 0<n) (by decide : 0<26) w hw
             ∀ s∈J,SharpAt (geom F s) n 0 1 R (rootM k n) p (W s)) :
    occurrenceCost (lengthEvent 0 i) k n ≤ Load.unitCap k * ∑ s∈J,W s := by
  have hn : 0<n := by omega
  let F := coarse k hn (by decide : 0<26) w hw
  let D := coarseRate k hn (by decide : 0<26) w hw
  have fresh (z : Row F) (b : ℕ) (v : 1 ≤ b) :
      loose b (entry F z).d.Q ∧ ∀ a,loose b ((entry F z).d.A a) :=
    ⟨looseObs (j:=0) (k:=k) (by omega) ((label F z).1.val),
      fun a => trackLoose (d:=b) (by omega) k (witnessCell (label F z).1) ((label F z).2 a)⟩
  have e := covered F (le_refl (1:ℚ)) (coarseReach k hn (by decide) w hw)
  rw [one_pow,one_mul] at e
  have bill := sharpSweep F D (C:=1) zero_le_one (rootMnn k n)
    (fun j => by rw [one_mul];exact rootRoll (k:=k) hn w hw j) R lo hi fresh np
    (fun z => (entry F z).d.residualBill lo hi np (fresh z 10 (by decide)).1
      (fresh z 10 (by decide)).2 check) J sub W price
  rw [one_mul] at bill
  exact e.trans (mul_le_mul_of_nonneg_left bill (Load.capPos _))
#print axioms pairedRoot
end Forest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

