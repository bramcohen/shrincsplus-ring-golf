import Alias29ContactsPairInnerDigits
import Alias29ContactsPairCapLoop
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Finset PhysicalRanks Contacts FastPairs
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 11000

def cellDen : ℕ := 2080800*1020^3*6120^3
def cellInt (k : ℕ) (i : Bool) (r : ℕ) :=
  if k≥4 ∨ r≥4 then cellDen else
  match k,r with
  | 0,0 => if i then 0 else 0
  | 0,1 => if i then 1475197939055322316800000 else 0
  | 0,2 => if i then 10562043746993618488320000 else 491732646351774105600000
  | 0,3 => if i then 27828002517009637458816000 else 9113357480005931719680000
  | 1,0 => if i then 16060774828595797094400000 else 1128685023083151360000000
  | 1,1 => if i then 34895002686342018393600000 else 11235267328391909683200000
  | 1,2 => if i then 58823295236928055082304000 else 30306162154893275266560000
  | 1,3 => if i then 85283925078839635875960000 else 55059093771484365099072000
  | 2,0 => if i then 68787805256937154851840000 else 37556360736351388876800000
  | 2,1 => if i then 94259189880906883588224000 else 63268853435663896396800000
  | 2,2 => if i then 120122281361318819998550400 else 90496522304201890203264000
  | 2,3 => if i then 145203856607125337766086160 else 117555765772388439936585600
  | 3,0 => if i then 128482031924011788367104000 else 100718410487809819299840000
  | 3,1 => if i then 151887498281855163535161600 else 125766593856135903193344000
  | 3,2 => if i then 174272760574934336379180000 else 150104330465083766554809600
  | 3,3 => if i then 195227457095728205351568724 else 173089117291586055653416800
  | _,_ => cellDen

def cellMean (k : ℕ) (i : Bool) (r : ℕ) :=
  (startCell k i true r + startCell k i false r)/2

theorem cellSmall (k r : ℕ) (i : Bool) (a : k<4) (b : r<4) :
    cellMean k i r = (cellInt k i r:ℚ)/cellDen := by
  cases i
  · simp only [cellMean,startCell,Bool.false_eq_true,if_false]
    interval_cases k <;> interval_cases r
    · rw [firstCond00];norm_num [cellInt,cellDen]
    · rw [firstCond01];norm_num [cellInt,cellDen]
    · rw [firstCond02];norm_num [cellInt,cellDen]
    · rw [firstCond03];norm_num [cellInt,cellDen]
    · rw [firstCond10];norm_num [cellInt,cellDen]
    · rw [firstCond11];norm_num [cellInt,cellDen]
    · rw [firstCond12];norm_num [cellInt,cellDen]
    · rw [firstCond13];norm_num [cellInt,cellDen]
    · rw [firstCond20];norm_num [cellInt,cellDen]
    · rw [firstCond21];norm_num [cellInt,cellDen]
    · rw [firstCond22];norm_num [cellInt,cellDen]
    · rw [firstCond23];norm_num [cellInt,cellDen]
    · rw [firstCond30];norm_num [cellInt,cellDen]
    · rw [firstCond31];norm_num [cellInt,cellDen]
    · rw [firstCond32];norm_num [cellInt,cellDen]
    · rw [firstCond33];norm_num [cellInt,cellDen]
  simp only [cellMean,startCell,if_true,innerFormula,rapidEq]
  interval_cases k <;> interval_cases r
  · rw [inner00];norm_num [cellInt,cellDen]
  · rw [inner01];norm_num [cellInt,cellDen]
  · rw [inner02];norm_num [cellInt,cellDen]
  · rw [inner03];norm_num [cellInt,cellDen]
  · rw [inner10];norm_num [cellInt,cellDen]
  · rw [inner11];norm_num [cellInt,cellDen]
  · rw [inner12];norm_num [cellInt,cellDen]
  · rw [inner13];norm_num [cellInt,cellDen]
  · rw [inner20];norm_num [cellInt,cellDen]
  · rw [inner21];norm_num [cellInt,cellDen]
  · rw [inner22];norm_num [cellInt,cellDen]
  · rw [inner23];norm_num [cellInt,cellDen]
  · rw [inner30];norm_num [cellInt,cellDen]
  · rw [inner31];norm_num [cellInt,cellDen]
  · rw [inner32];norm_num [cellInt,cellDen]
  · rw [inner33];norm_num [cellInt,cellDen]

theorem cellUpper (k : ℕ) (i : Bool) (r : ℕ) :
    cellMean k i r ≤ (cellInt k i r:ℚ)/cellDen := by
  by_cases h : k≥4 ∨ r≥4
  · have f (d) : startCell k i d r ≤ 1 := by
      unfold startCell;split
      · exact innerRange .. 
      exact (centeredRange k r).2.2
    unfold cellInt; rw [if_pos h,div_self (by unfold cellDen;positivity)]
    unfold cellMean
    linarith only [f true,f false]
  exact (cellSmall k r i (by omega) (by omega)).le
#print axioms cellUpper
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
