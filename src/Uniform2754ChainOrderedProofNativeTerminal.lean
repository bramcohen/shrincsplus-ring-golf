import Alias29PinAllWays
import Uniform2754ChainOrderedProofNativeMemo
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000

open Reentry.Uniform2754.HighSource.LateCount.Full
open Reentry.Uniform2754.HighSource.Return.OrbitBill
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
namespace Census


open Reentry.Partial Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Alias29
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open Reentry.Uniform2754.HighSource.Return.OrbitBill
open _root_.Alias29.FastEnd (Book)
open Cover

def end8 (L : Book) (a b : ℕ) := (FastEnd.full L a b : ℚ) / fullDen8 a b
def end4 (L : Book) (a b : ℕ) := (FastEnd.second L 0 a b : ℚ) / (priceDen4 (a+b)*1020^5)

theorem end8Eq (L : Book) (ok : L.valid) (a b : ℕ) : end8 L a b = table8 a b := by
  rw [end8,fullEq8 L ok,mul_div_cancel_left₀]
  unfold fullDen8 priceDen4
  positivity

theorem end4Eq (L : Book) (ok : L.valid) (a b : ℕ) : end4 L a b = Coins.Forty.due a b := by
  rw [end4,secondEq4 L ok,mul_div_cancel_left₀]
  · rw [backPriceEq4,Coins.Forty.due,←Coins.Visits.deltaFirst a b 0,delta8]
  unfold priceDen4
  positivity

def adjusted (L : Book) (p : Fin 44) (g : List Tile) (a t : ℕ) :=
  choices univ (fee p g) (end8 L a) t

def carried8 (L : Book) (p : Fin 44) (g : List Tile) (a t : ℕ) :=
  let D := (2:ℚ)^(36-(p.val+1))
  (adjusted L p g (a+1) t+
     (D-1)*(adjusted L p g a t+(1/2^8)*adjusted L p g a (t+1))) / D

def carried4 (L : Book) (p : Fin 44) (g : List Tile) (a t : ℕ) :=
  Fourth.Batch40.offFee p (generation g) * end4 L a t +
    ((2:ℚ)^generation g * (1/2^(40-(p.val+1)))) * end4 L (a+1) t

theorem carried8Eq (L : Book) (ok : L.valid) (p : Fin 44) (g : List Tile) (a t : ℕ) :
    carried8 L p g a t = carrierEnd p g a t := by
  have eq : end8 L = table8 := funext fun i => funext fun j => end8Eq L ok i j
  simp only [carried8,adjusted,eq,carrierEnd,coverage]

theorem carried4Eq (L : Book) (ok : L.valid) (p : Fin 44) (g : List Tile) (a t : ℕ) (hi : p.val<40) :
    carried4 L p g a t = Fourth.ending p g a t := by
  rw [carried4,Fourth.ending,Fourth.carried,Fourth.Batch40.carryEq _ _ hi,end4Eq L ok,end4Eq L ok]

def fromBook (L : Book) (p : Fin 44) (d a b : ℕ) :=
  let G := templates (span p.val) d
  if p.val<36 then
    ∑ g∈G,(d.factorial:ℚ)*generationFactor p g * carried8 L p g a b
  else if p.val<40 then
    ∑ g∈G,(d.factorial:ℚ)*carried4 L p g a b
  else
    ∑ g∈G,(d.factorial:ℚ)*Reentry.Uniform2754.HighSource.sizeFactor g.length*Close.ending p g a b

theorem fromBookEq (L : Book) (ok : L.valid) (p : Fin 44) (d a b : ℕ) :
    fromBook L p d a b = coefficient p d a b := by
  unfold fromBook coefficient
  dsimp only
  split
  · simp only [carried8Eq L ok]
  split
  · rename_i hi
    exact sum_congr rfl fun g _ => by rw [carried4Eq L ok _ _ _ _ hi]
  rfl

def bookGrid (L : Book) (u v : ℕ) (k : Fin 3) (p : Fin 44) (s m : ℕ)
    (tag : Paired.Status → Group) (G : List Group) :=
  replay (fun c r => ⌈(v:ℚ)*fromBook L p m c r⌉₊) m
    (G.map (tick u ∘ ceilingRates k p.val s m tag)) 0

theorem bookGridEq (L : Book) (ok : L.valid) (u v : ℕ) (k : Fin 3) (p : Fin 44) (s m : ℕ)
    (tag : Paired.Status → Group) (G : List Group) :
    chargeNat u v k p s m tag G = entry3 (bookGrid L u v k p s m tag G) m 0 0 := by
  have q : fromBook L = coefficient := by funext p m a b;exact fromBookEq L ok _ _ _ _
  rw [bookGrid,q]
  exact quoteReplay ..
#print axioms fromBookEq
#print axioms bookGridEq
end Census
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
