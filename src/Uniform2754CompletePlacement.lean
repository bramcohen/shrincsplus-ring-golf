import Uniform2754CompleteCharge
import Uniform2754CompleteForced
import Uniform2754CompleteCarrier
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {n j h : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}
    {xs : List (Cover.Mark (Fin n))} (v : Population k n j x)

namespace Auxiliary
variable {H : Ticket → Prop} {t d : ℕ}

variable {U : Fin n → Finset Ticket} {i : Fin n}

/-- A carrier departing before the marker leaves the real ticket alone. -/
theorem earlyCharge (P : Bucket n → Prop) (F : Bucket n × Ticket → ℚ)
    (pin : Ticket → Ticket)
    (pay : ∀ a ∈ Fintype.piFinset U, Masks.ind (P a) ≤ avg (fun v => F (a,pin v))) :
    probability (fun a => a ∈ Fintype.piFinset U ∧ P a) ≤
      avg (fun v => batchPrice U F (pin v)) := by
  rw [restricted]
  refine (div_le_div_of_nonneg_right (sum_le_sum pay) (Nat.cast_nonneg _)).trans_eq ?_
  unfold batchPrice avg
  rw [← sum_div,← sum_div,sum_comm,div_right_comm]

open Reentry.Partial Reentry.Paired
variable {p : Fin 44} {g : List Tile} {m : Fin 8}

def place (i : Fin n) (p : Fin 44) (s d : ℕ) (k : Fin 3) (y : Ticket)
    (a : Bucket n) (v : Ticket) : Bucket n × Ticket :=
  if d < s then (a,v) else
    insertPair i a (couple p.val (p.val+1+s) y
      ((firstFrame k y p.val).turnBit false) (a i,v))

/-- Charge a single prefix region using its marked ticket at the last
slot. The price F is common to all stopping branches. -/
theorem regionCharge (v : Population k n p.val x) (h : g.length ≤ n)
    (near : Fin g.length) (key : g.get near = (generation g,size (generation g)))
    (endAt : p.val+1+generation g < 46) (d : ℕ) (y : Ticket)
    (F : Bucket n × Ticket → ℚ)
    (pay : ∀ a ∈ Fintype.piFinset (populationBatch v (fixedMarks g h)),
      Masks.ind (Reentry.Uniform2754.HighSource.suffix k n y p.val a) ≤
        avg (fun z => F (place (Fin.castLEEmb h near) p (generation g) d k y a
          (force p.val d (len (generation g) d) z)))) :
    probability (fun a => a ∈ Fintype.piFinset (populationBatch v (fixedMarks g h)) ∧
      Reentry.Uniform2754.HighSource.suffix k n y p.val a) ≤
      avg (fun z => batchPrice (populationBatch v (fixedMarks g h)) F
        (force p.val d (len (generation g) d) z)) := by
  by_cases early : d < generation g
  · apply earlyCharge
    simpa only [place,if_pos early] using pay
  have last : p.val+1+(g.get near).1 ≤ 46 := by rw [key];exact endAt.le
  have st := fixedExposed v h near last
  rw [key] at st
  refine chargeRun (i:=Fin.castLEEmb h near) (by unfold len;omega)
    endAt rfl st y ((firstFrame k y p.val).turnBit false) _ F ?_
  simpa only [place,if_neg early] using pay

#print axioms regionCharge
end Auxiliary
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
