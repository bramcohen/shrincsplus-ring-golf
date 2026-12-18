import Uniform2754ChainPrefixProofReady
import Uniform2754ChainPrefixProofCrowd
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3800000
set_option maxRecDepth 14000

open Reentry.Uniform2754.HighSource.LateCount.Full
open Reentry.Uniform2754.HighSource.Return.OrbitBill
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
namespace Census
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


open Reentry.Uniform2754.HighSource
open Reentry.Paired Reentry.Paired.Forest

open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest (LivePacket atTime free live)


open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest (LivePacket)
local notation "creditS" => Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.credit


variable {b : Fin 11} {c : ℕ} {p : Fin 44} {m : Fin 9} {K : Type} [DecidableEq K]



open Reentry.Paired.Forest.Single
open Reentry.Paired.Forest.Single.Prefix
open Mixed.Coarse


open Mixed


open Mixed.Packed


open Mixed.Ending



open Mixed.Ending.Invoice (Cert)



open Mixed.Kernel

def seed (u n bits : ℕ) (C : Switches) (p : Fin 44) :=
  runSheet u n (blockAt p) bits (sourceDeck n u) C
    (readySheet p (blockAt p) (p.val%4) u n) ((blockAt p).val-8)

theorem atEight (u n bits : ℕ) (C : Switches) (p : Fin 44) (hp : 32 ≤ p.val) :
    readyTotal p (blockAt p) (p.val%4) u n bits C =
      (Kernel.entry u n 8 bits (sourceDeck n u) C (seed u n bits C p):ℚ) /
        ((u:ℚ)^n * Mixed.Packed.scale u 8 n (Ending.Invoice.denominator n)) := by
  have hb : 8 ≤ (blockAt p).val := by simp only [blockAt]; omega
  have eq := Kernel.align u n (blockAt p) bits (sourceDeck n u) C
    (readySheet p (blockAt p) (p.val%4) u n) 8 hb 8 le_rfl
  rw [show (blockAt p).val-(8 : Fin 11).val+8=(blockAt p).val from Nat.sub_add_cancel hb] at eq
  have sc : ∀ a : ℕ, 8 ≤ a → a < 11 → Mixed.Packed.scale u a n (Ending.Invoice.denominator n) =
      Mixed.Packed.scale u 8 n (Ending.Invoice.denominator n) := by
    intro a ha hl
    have e : a=8 ∨ a=9 ∨ a=10 := by omega
    rcases e with rfl|rfl|rfl <;> rfl
  unfold readyTotal Kernel.entry seed
  rw [eq,sc _ hb (blockAt p).isLt]
  rfl

def combinedCharge (bits : ℕ) (k : Fin 3) (i : Fin 28) (C : Switches) :=
  let u := Event.width k
  let n := i.val+1
  Late.scale k i * (Load.unitCap k *
    ((collected u n 8 bits (sourceDeck n u) C activeDates (seed u n bits C):ℚ) /
      ((u:ℚ)^n * Mixed.Packed.scale u 8 n (Ending.Invoice.denominator n))))

theorem allDates (bits : ℕ) (k : Fin 3) (i : Fin 28) (C : Switches) :
    (∑ p ∈ activeDates, Late.direct p k i) ≤ combinedCharge bits k i C := by
  let u := Event.width k
  let n := i.val+1
  have h := sumEntry u n 8 bits (sourceDeck n u) C (widthOK k)
    (fun a _ => sourceOK _ _ a) activeDates (seed u n bits C)
  have hh : 0 ≤ Late.scale k i := by unfold Late.scale Load.commonPrice Load.common; positivity
  refine le_trans (sum_le_sum (s:=activeDates) fun p hp =>
    readyAt bits k i C p (mem_filter.mp hp).2) ?_
  unfold readyDirect combinedCharge
  simp only [←mul_sum]
  apply mul_le_mul_of_nonneg_left _ hh
  apply mul_le_mul_of_nonneg_left _ (Load.capPos k)
  have e := sum_congr (show activeDates = activeDates from rfl)
    (fun p hp => atEight u n bits C p (mem_filter.mp hp).2)
  change (∑ p ∈ activeDates, readyTotal p (blockAt p) (p.val%4) u n bits C) ≤ _
  rw [e]
  rw [←sum_div,←Nat.cast_sum]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by positivity)

#print axioms allDates
end Census
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
