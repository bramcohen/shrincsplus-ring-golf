import Uniform2754ChainLateProofDpOffer
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open Reentry.Paired Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
namespace StopCover
namespace Ranked
variable {n : ℕ}
open CensusDp

variable (j t : ℕ) (rate : ℕ → ℕ → Bool → ℚ) (h : Hist) (i m : ℕ)
    (f : Output → ℚ) (C used : Finset (Fin n)) (c : Bool)

def directMultiplier (center hit : Bool) :=
  if center || hit then (1 : ℚ) else if rebated j (CensusDp.base j) t h.flags && !h.pending then 1 else 2

def Action.actionRate : Action n → ℚ
  | .idle => 1
  | .single l center hit =>
      laneRate rate (addition C l) used t (if center then 2049 else 1024) l / 2 *
        directMultiplier j t h center hit
  | .duo q => laneRate rate (addition C (q c)) used (t+1) 1024 (q c) *
      laneRate rate (addition C (q (!c))) used (t+1) 1023 (q (!c))

def Action.charge (act : Action n) :=
  act.actionRate j t rate h C used c * f (act.output j t h i m (act.newCount C))

theorem addition_of_mem {O : Finset (Fin n)} {l : Fin n} {a : ℕ}
    (ha : a ∈ range 2) (mem : l ∈ poolSet C O a) : addition C l = a := by
  rw [mem_range] at ha
  unfold poolSet at mem
  split at mem
  next e => rw [addition,if_pos (mem_sdiff.mp mem).1,e]
  next => rw [addition,if_neg (mem_sdiff.mp mem).2]; omega

theorem idle_charge (allow : allowIdle h m) :
    Action.idle.charge j t rate h i m f C used c = noFresh j t h i m f := by
  unfold noFresh
  dsimp only
  rw [if_pos allow]
  simp [Action.charge,Action.actionRate,Action.output,Action.extraLive,Action.nextPair,
    Action.newCount,Action.hasExtra,Action.active,Action.code]

theorem duo_charge (l q : Fin n) :
    (Action.duo (orderedPair c l q)).charge j t rate h i m f C used c =
      laneRate rate (addition C l) used (t+1) 1024 l *
      laneRate rate (addition C q) used (t+1) 1023 q *
      f (out j t h (joined i m) (addition C l + addition C q) true h.pending true 3) := by
  cases c <;> simp [Action.charge,Action.actionRate,Action.output,Action.extraLive,Action.nextPair,
    Action.newCount,Action.hasExtra,Action.active,Action.code,orderedPair,add_comm]

#print axioms idle_charge
#print axioms duo_charge
end Ranked
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
