import Alias29ContactsPairInnerDigits
import Alias29ContactsPairLastTerms
import Alias29ContactsPairInnerCalc
import Alias29ContactsPairTerminal
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 11000
section
open Finset PhysicalRanks Contacts FastPairs
open scoped Classical
def innerCell (k r : ℕ) (d : Bool) :=
  ∑ i : Column, PhysicalRanks.uniform i * ∑ m : Masks.Mask, Masks.sign m *
    (PhysicalRanks.price (oneKey i m) 1 0 ^ k * PhysicalRanks.price (oneKey i m) 0 (1/6) ^ r *
      fixedAvoid d false i m)
theorem bothQuiet (i : Column) (m : Masks.Mask) :
    fixedAvoid true false i m + fixedAvoid false false i m =
    ((centerAt i m 1024 + centerAt i m 1025 : ℕ) : ℚ)/1020 := by
  have e (d : Site) := congrArg (fun n : ℕ => (n:ℚ)) (siteTotal i m d)
  simp only [Nat.cast_add,Nat.cast_ofNat] at e
  rw [fixedAvoid,fixedAvoid,show pairSite 0 true false=1024 from rfl,
    show pairSite 0 false false=1025 from rfl,Nat.cast_add]
  linarith only [e 1024,e 1025]

theorem innerFormula (k r : ℕ) :
    (innerCell k r true + innerCell k r false)/2 =
    (evalInner (FastPairs.mono k r) 165 : ℚ) / (2080800 * 1020^k * 6120^r) := by
  rw [innerCell,innerCell,innerSigned,←sum_add_distrib,sum_div,sum_div]
  apply sum_congr rfl
  intro i _
  rw [←mul_add,←sum_add_distrib,mul_sum,sum_div,sum_div]
  apply sum_congr rfl
  intro m _
  rw [←mul_add,←mul_add,bothQuiet,(numSite i m).2.1,(numSite i m).2.2,div_pow,div_pow]
  unfold PhysicalRanks.uniform FastPairs.mono
  push_cast
  ring
#print axioms innerFormula
end

section
open Finset PhysicalRanks Contacts
open scoped Classical
theorem innerRange (k r : ℕ) (d : Bool) : innerCell k r d ≤ 1 := by
  let K := Fin k
  let H := Fin r
  let w : (K ⊕ H) ⊕ Unit → Site → ℚ :=
    Sum.elim (fun j => fill 0 (PhysicalRanks.centered K H j) (PhysicalRanks.edge K (fun _ => 1) j))
      (fun _ s => if s=pairSite 0 d false then 1 else 0)
  have pos (j) (x : Site × Column) : 0 ≤ draws w j x := by
    apply div_nonneg _ (Nat.cast_nonneg _)
    cases j with
    | inl j =>
      exact (validFill 0 (PhysicalRanks.centered K H j) (PhysicalRanks.edge K (fun _ => 1) j)
        (by cases j <;> norm_num [PhysicalRanks.centered]) (by cases j <;> norm_num [PhysicalRanks.edge])
        (by cases j <;> norm_num [PhysicalRanks.centered,PhysicalRanks.edge])).pos _
    | inr => simp only [w,Sum.elim_inr];split <;> norm_num
  have unit (j) : ∑ x, draws w j x=1 := by
    rw [draws,drawSum]
    cases j with
    | inl => exact fillSum ..
    | inr => simp [w]
  have paid (t : Column) (m : Masks.Mask) (j : K ⊕ H) :
      (∑ x, draws w (.inl j) x * Masks.silent (decode (.inl j : (K ⊕ H) ⊕ Unit) x)
          (realize 0 t) m) =
      PhysicalRanks.price (oneKey t m) (PhysicalRanks.centered K H j) (PhysicalRanks.edge K (fun _ => 1) j) := by
    rw [←onePrice 0]
    have e := Masks.one realize (fun _ _ => rfl) (realize 0 t) m
      (fill 0 (PhysicalRanks.centered K H j) (PhysicalRanks.edge K (fun _ => 1) j)) (PhysicalRanks.edge K (fun _ => 1) j) (fillFlat ..)
    simpa only [draws,w,Sum.elim_inl,decode,show (realize 0 t).x=0 from rfl,fillCenter] using e
  have eq : moment 0 w 1 = innerCell k r d := by
    unfold moment
    simp only [pow_one]
    rw [Masks.firstMoment,innerCell]
    apply sum_congr rfl
    intro i _
    congr 1
    apply sum_congr rfl
    intro m _
    rw [Fintype.prod_sum_type]
    simp only [paid,basisCost,K,H,Fintype.card_fin,Fintype.prod_unique]
    rw [←exactAvoid 0 d false i m]
    rfl
  rw [←eq]
  have total : ∑ t : Sample ((K ⊕ H) ⊕ Unit), ∏ h, draws w h (t h) = 1 := by
    rw [←Fintype.prod_sum (draws w)]
    simp [unit]
  apply le_trans _ total.le
  unfold moment Masks.average
  apply sum_le_sum
  intro t _
  simp only [pow_one]
  exact mul_le_of_le_one_right (prod_nonneg (fun h _ => pos _ _)) (fractionLe 0 t)
#print axioms innerRange
end

section
open Finset PhysicalRanks Contacts
open scoped Classical
def endRates (w : Window) (q : ℕ) : List ℕ :=
  List.replicate (if w.ty=2 then 1 else 0) 16 ++
  List.replicate (w.z-min w.tz w.z) 4 ++
  List.replicate (min w.tz w.z) 8 ++
  List.replicate (q-w.k-w.x-w.y-w.z) (if w.z=4 then 4 else 1)

theorem endRatesOK (w : Window) (q : ℕ) : ∀ j ∈ endRates w q, j≤16 := by
  intro j h
  simp [endRates,List.mem_replicate] at h
  split_ifs at h <;> omega

def sideValue (x : HitKey) (j : ℕ) : ℚ :=
  PhysicalRanks.price x 0 (j/2048)

theorem endRatesEq (w : Window) (q : ℕ) (h : validState w q) (x : HitKey) :
    totalView w q (fun s => PhysicalRanks.price x s.live.toNat s.guardRate) =
      PhysicalRanks.price x 1 0 ^ w.k * ((endRates w q).map (sideValue x)).prod := by
  have t := h.2.2.1
  have e : min w.tz w.z - (if w.tz=2 then 1 else 0) + (if w.tz=2 then 1 else 0) =
      min w.tz w.z := by unfold within at t;split_ifs <;> omega
  have f : PhysicalRanks.price x 0 0 = 1 := by unfold PhysicalRanks.price;ring
  have g : guardUnit (reserveStatus w)=(if w.z=4 then 4 else 1) := by
    unfold reserveStatus;split <;> rfl
  have l : (reserveStatus w).live.toNat=0 := by unfold reserveStatus;split <;> rfl
  simp only [totalView,blockProduct,palette,endRates,List.map_append,List.map_replicate,
    List.prod_append,List.prod_replicate,guardUnitEq,g,l,sideValue]
  have m (a t : ℕ) : (fictive a t).live.toNat = 0 := rfl
  simp only [m,show Status.centered.live.toNat=1 from rfl,
    show guardUnit .centered = 0 from rfl,show guardUnit (fictive 1 1)=0 from rfl,
    show guardUnit (fictive 2 1)=0 from rfl,show guardUnit (fictive 2 2)=0 from rfl,
    show guardUnit (fictive 2 4)=16 from rfl,show guardUnit (fictive 3 1)=4 from rfl,
    show guardUnit (fictive 3 2)=8 from rfl,show guardUnit (fictive 3 4)=8 from rfl,
    Nat.cast_one,Nat.cast_zero,zero_div,f,one_pow,one_mul,mul_one,←pow_add,e]
  norm_num
  ring
#print axioms endRatesEq
end

section
open Finset PhysicalRanks Contacts
open scoped Classical
def laterCost (f : ℕ → ℚ) : List ℕ → ℕ → ℚ
  | [],r => f r
  | j::L,r => let p := 6*(j:ℚ)/2048
              (1-p)*laterCost f L r + p*laterCost f L (r+1)

theorem laterMono {f g : ℕ → ℚ} (z : ∀ j, f j ≤ g j)
    (L : List ℕ) (ok : ∀ j ∈ L, j≤16) (r : ℕ) : laterCost f L r ≤ laterCost g L r := by
  induction L generalizing r with
  | nil => exact z r
  | cons j L ih =>
    have h : (j:ℚ) ≤ 16 := by exact_mod_cast ok j (by simp)
    have e : ∀ a∈L,a≤16 := fun a t => ok a (List.mem_cons_of_mem j t)
    rw [laterCost,laterCost]
    exact add_le_add (mul_le_mul_of_nonneg_left (ih e r) (by linarith))
      (mul_le_mul_of_nonneg_left (ih e (r+1)) (by positivity))

def cellExtra (i d : Bool) (t : Column) (m : Masks.Mask) :=
  if i then fixedAvoid d false t m else 1
def startCell (k : ℕ) (i d : Bool) (r : ℕ) :=
  if i then innerCell k r d else firstCond k r

theorem markedLoop (k : ℕ) (i d : Bool) (L : List ℕ) (r : ℕ) :
    laterCost (startCell k i d) L r =
    ∑ t : Column, PhysicalRanks.uniform t * ∑ m : Masks.Mask, Masks.sign m *
      ((PhysicalRanks.price (oneKey t m) 1 0 ^ k *
        PhysicalRanks.price (oneKey t m) 0 (1/6) ^ r) *
        (L.map (sideValue (oneKey t m))).prod * cellExtra i d t m) := by
  induction L generalizing r with
  | nil =>
    cases i <;> simp [laterCost,startCell,firstCond,innerCell,cellExtra]
  | cons j L ih =>
    have a (x : HitKey) : sideValue x j = (6*(j:ℚ)/2048)*PhysicalRanks.price x 0 (1/6) +
        (1-6*(j:ℚ)/2048) := by unfold sideValue PhysicalRanks.price;ring
    rw [laterCost,ih,ih,mul_sum,mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro t _
    simp only [mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro m _
    rw [List.map_cons,List.prod_cons,a,pow_succ]
    ring

theorem endLoop (q : ℕ) (w : Window) (v : validState w q) (i d : Bool) :
    terms q w i d = laterCost (startCell w.k i d) (endRates w q) 0 := by
  rw [markedLoop]
  simp only [terms,endRatesEq w q v,pow_zero,mul_one,cellExtra]
#print axioms endLoop
end

section
open Finset PhysicalRanks Contacts FastPairs
open scoped Classical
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

open Finset PhysicalRanks Contacts
open scoped Classical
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
