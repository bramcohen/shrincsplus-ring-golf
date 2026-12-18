import Alias29ContactsPairCapCodes
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Finset PhysicalRanks Contacts
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 11000

def satNext (r : ℕ) := min 4 (r+1)
def chargeInt (k : ℕ) (i : Bool) : List ℕ → ℕ → ℕ
  | [],r => cellInt k i r
  | j::L,r => (2048-6*j)*chargeInt k i L r + 6*j*chargeInt k i L (satNext r)

def chargeDen (L : List ℕ) := 2048^L.length * cellDen
theorem chargePos (L : List ℕ) : 0 < chargeDen L := by unfold chargeDen cellDen;positivity
theorem chargeSat (k : ℕ) (i : Bool) (L : List ℕ) (r : ℕ) (h : 4≤r) :
    chargeInt k i L r = chargeInt k i L 4 := by
  induction L with
  | nil =>
    simp only [chargeInt]; unfold cellInt; rw [if_pos (Or.inr h),if_pos (Or.inr le_rfl)]
  | cons j L ih =>
    have z : satNext r=satNext 4 := by unfold satNext;omega
    rw [chargeInt,chargeInt,ih,z]

theorem chargeNext (k : ℕ) (i : Bool) (L : List ℕ) (r : ℕ) :
    chargeInt k i L (satNext r) = chargeInt k i L (r+1) := by
  by_cases v : 4≤r+1
  · rw [chargeSat _ _ _ (r+1) v,satNext,min_eq_left v]
  rw [satNext,min_eq_right (by omega)]

theorem loopInt (k : ℕ) (i : Bool) (L : List ℕ) (ok : ∀ j ∈ L,j≤16) (r : ℕ) :
    laterCost (fun n => (cellInt k i n:ℚ)/cellDen) L r =
      (chargeInt k i L r : ℚ)/chargeDen L := by
  induction L generalizing r with
  | nil => simp [laterCost,chargeInt,chargeDen]
  | cons j L ih =>
    have h : 6*j≤2048 := by have := ok j (by simp);omega
    have v : ∀ t ∈ L,t≤16 := fun t e => ok t (List.mem_cons_of_mem j e)
    have a : chargeDen (j::L)=2048*chargeDen L := by
      simp only [chargeDen,List.length_cons,pow_succ'];ring
    rw [laterCost,ih v,ih v,chargeInt,chargeNext,a]
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub h,Nat.cast_ofNat]
    ring

theorem loopMean (k : ℕ) (i : Bool) (L : List ℕ) (r : ℕ) :
    (laterCost (startCell k i true) L r + laterCost (startCell k i false) L r)/2 =
      laterCost (cellMean k i) L r := by
  induction L generalizing r with
  | nil => rfl
  | cons j L ih =>
    rw [laterCost,laterCost,laterCost,←ih,←ih]
    ring

theorem capPrice (w : Window) (q : ℕ) (h : validState w q) (i : Bool) :
    (terms q w i true + terms q w i false)/2 ≤
      (chargeInt w.k i (endRates w q) 0 : ℚ)/chargeDen (endRates w q) := by
  rw [endLoop q w h,endLoop q w h,loopMean,←loopInt _ _ _ (endRatesOK w q)]
  exact laterMono (cellUpper _ _) _ (endRatesOK _ _) _
#print axioms capPrice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
