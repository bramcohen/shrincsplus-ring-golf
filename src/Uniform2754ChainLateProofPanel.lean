import Uniform2754ChainLateProofSummaries
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


open Reentry.Paired Reentry.Paired.Forest Paths Single
open _root_.Alias29.CDF
variable {B : Type} [Fintype B] [DecidableEq B]

def maskDemand (s : B → ℕ → Signal) (j : ℕ) (b : Fin 11) (u : Bool)
    (d : Mask) (h : B → ℕ) : ℚ :=
  if trafficOK (fun t => readTraffic h (fun v => s v t)) j b u d then 1 else 0

def tallyPrice (j : ℕ) (b : Fin 11) (u : Bool) (d : Mask) (c : Test → ℕ) : ℚ :=
  if verdict j b u d c then 1 else 0

def maskSum (w : B → ℚ) (s : B → ℕ → Signal) (n j : ℕ) (b : Fin 11)
    (u : Bool) (d : Mask) :=
  advance (univ.image (flagKey s b d)) (ratesBy w (flagKey s b d))
    (tick (testLimit j b u d)) (tallyPrice j b u d) n 0

theorem maskEval (w : B → ℚ) (s : B → ℕ → Signal) (n j : ℕ) (b : Fin 11)
    (u : Bool) (d : Mask) :
    convolution w (maskDemand s j b u d) n 0 = maskSum w s n j b u d := by
  unfold maskSum
  rw [← smallTable]
  have e : maskDemand s j b u d =
      fun h => tallyPrice j b u d (clipped (testLimit j b u d) (flagKey s b d) h) := by
    funext h
    unfold maskDemand tallyPrice
    simp only [verdictEq]
  rw [e]

theorem oneBlock (w : B → ℚ) (s : B → ℕ → Signal) (q : Fin 11 → B → Choice)
    (n j : ℕ) (b : Fin 11) (u : Bool) (d : Mask) (hb : 4*b.val ≤ j) :
    convolution w (fun h => maskDemand s j b u d h * slotByType j h q b d) n 0 =
      avg (fun a : Fin (Paths.radix b.val) => ∑ z : Masks.Mask,
        orientation (fixedMask (j-4*b.val) d) z *
          maskSum (fun v => w v * stripAt b (j-4*b.val) (q b v) a z) s n j b u d) := by
  rw [peelSlot w (maskDemand s j b u d) n j q b d hb]
  simp_rw [maskEval]

#print axioms oneBlock
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
