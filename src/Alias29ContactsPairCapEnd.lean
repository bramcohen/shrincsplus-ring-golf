import Alias29ContactsPairCapCodes
import Alias29ContactsPairLastScale
import Alias29ContactsPairPackedCheck
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Finset PhysicalRanks Contacts
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 11000
section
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

section
section
def rises (f : ℕ → ℚ) := ∀ r, f r ≤ f (r+1)
def validRates (L : List ℕ) := ∀ j ∈ L,j≤16
def curve (k : ℕ) (i : Bool) (r : ℕ) := (cellInt k i r : ℚ)/cellDen

theorem risingCell (k : ℕ) (i : Bool) : rises (curve k i) := by
  intro r
  unfold curve
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  by_cases p : k≥4 ∨ r≥4
  · have t : k≥4 ∨ r+1≥4 := by omega
    unfold cellInt
    rw [if_pos p,if_pos t]
  have x : k<4 := by omega
  have y : r<4 := by omega
  interval_cases k <;> interval_cases r <;> cases i <;> decide

theorem laterRises {f : ℕ → ℚ} (hf : rises f) {L : List ℕ} (ok : validRates L) :
    rises (laterCost f L) := by
  induction L with
  | nil => exact hf
  | cons j L ih =>
    have z : (j:ℚ) ≤ 16 := by exact_mod_cast ok j (by simp)
    have e := ih (fun a v => ok a (List.mem_cons_of_mem j v))
    intro r
    rw [laterCost,laterCost]
    exact add_le_add (mul_le_mul_of_nonneg_left (e _) (by linarith))
      (mul_le_mul_of_nonneg_left (e _) (by positivity))

theorem laterPerm (f : ℕ → ℚ) {L M : List ℕ} (h : L.Perm M) (r : ℕ) :
    laterCost f L r = laterCost f M r := by
  induction h generalizing r with
  | nil => rfl
  | cons j p ih => rw [laterCost,laterCost,ih,ih]
  | swap j k L => simp only [laterCost];ring
  | trans p q h i => rw [h,i]

theorem laterRaise {f : ℕ → ℚ} (hf : rises f) {L M : List ℕ} {a b : ℕ}
    (ok : validRates M) (y : a≤b) (z : a≤16)
    (v : ∀ r,laterCost f L r ≤ laterCost f M r) (r : ℕ) :
    laterCost f (a::L) r ≤ laterCost f (b::M) r := by
  have h := laterRises hf ok r
  have m : (a:ℚ)≤16 := by exact_mod_cast z
  have t : (a:ℚ)≤b := by exact_mod_cast y
  rw [laterCost,laterCost]
  apply le_trans (add_le_add (mul_le_mul_of_nonneg_left (v r) (show 0 ≤ 1-6*(a:ℚ)/2048 by linarith))
    (mul_le_mul_of_nonneg_left (v (r+1)) (show 0 ≤ 6*(a:ℚ)/2048 by positivity)))
  nlinarith only [mul_nonneg (sub_nonneg.mpr t) (sub_nonneg.mpr h)]

theorem upperExtra {f : ℕ → ℚ} (hf : rises f) {M : List ℕ}
    (ok : validRates M) (b r : ℕ) :
    laterCost f M r ≤ laterCost f (b::M) r := by
  have h := laterRises hf ok r
  rw [laterCost]
  nlinarith only [mul_nonneg (Nat.cast_nonneg b) (sub_nonneg.mpr h)]
#print axioms laterRaise
end

def broadList : ℕ → ℕ → List ℕ
  | 0,_ => []
  | n+1,t => (if t=0 then 4 else 8)::broadList n (t-1)
theorem broadListOK (n t : ℕ) : validRates (broadList n t) := by
  induction n generalizing t with
  | zero => simp [validRates,broadList]
  | succ n ih =>
    intro j h
    rw [broadList,List.mem_cons] at h
    rcases h with e|e
    · rw [e];split <;> decide
    exact ih _ j e

theorem broadListHigh {f : ℕ → ℚ} (hf : rises f) (n t : ℕ) (L M : List ℕ)
    (l : L.length+M.length ≤ n) (x : L.length≤t)
    (lo : ∀ i ∈ L,i≤8) (hi : ∀ i ∈ M,i≤4) (r : ℕ) :
    laterCost f (L++M) r ≤ laterCost f (broadList n t) r := by
  induction n generalizing t L M r with
  | zero =>
    have e : L=[] := List.length_eq_zero_iff.mp (by omega)
    have g : M=[] := List.length_eq_zero_iff.mp (by omega)
    rw [e,g];exact le_rfl
  | succ n ih =>
    rw [broadList]
    cases L with
    | cons j L =>
      simp only [List.length_cons] at x l
      have a := lo j (by simp)
      rw [List.cons_append]
      exact laterRaise hf (broadListOK _ _) (by split <;> omega) (by omega)
        (ih _ L M (by omega) (by omega) (fun i v => lo i (by simp [v])) hi) r
    | nil =>
      rw [List.nil_append]
      cases M with
      | nil =>
        exact (ih (t-1) [] [] (by simp) (by simp) (by simp) (by simp) r).trans
          (upperExtra hf (broadListOK _ _) _ r)
      | cons j M =>
        have a := hi j (by simp)
        simp only [List.length_cons,List.length_nil] at l
        exact laterRaise hf (broadListOK _ _) (by split <;> omega) (by omega)
          (ih _ [] M (by simp;omega) (by simp) (by simp) (fun i v => hi i (by simp [v]))) r
#print axioms broadListHigh
end

section
def broadRates (n : ℕ) := if n≤1 then List.replicate n 16 else 16::broadList n 2
theorem broadRatesOK (n : ℕ) : validRates (broadRates n) := by
  intro j h
  unfold broadRates at h
  split at h
  · rw [List.mem_replicate] at h;omega
  rw [List.mem_cons] at h
  rcases h with rfl|h
  · exact le_rfl
  exact broadListOK n 2 j h

theorem lengthRates (w : Window) (q : ℕ) (v : validState w q) :
    (endRates w q).length ≤ q-w.k := by
  have a := v.2.1.2.2
  have b := v.2.2.2
  simp only [endRates,List.length_append,List.length_replicate]
  split_ifs <;> omega

theorem raiseAll {f : ℕ → ℚ} (hf : rises f) (L : List ℕ) (m : ℕ) (l : L.length ≤ m)
    (ok : validRates L) (r : ℕ) :
    laterCost f L r ≤ laterCost f (List.replicate m 16) r := by
  induction m generalizing L r with
  | zero =>
    have t : L=[] := List.length_eq_zero_iff.mp (by omega)
    rw [t];exact le_rfl
  | succ m ih =>
    have u : validRates (List.replicate m 16) := by
      intro j h;rw [List.mem_replicate] at h;omega
    rw [List.replicate_succ]
    cases L with
    | nil => exact (ih [] (by simp) ok r).trans (upperExtra hf u _ _)
    | cons j L =>
      have v := ok j (by simp)
      rw [List.length_cons] at l
      exact laterRaise hf u v v (ih L (by omega) (fun a h => ok a (List.mem_cons_of_mem j h))) _

theorem raiseTail {f : ℕ → ℚ} (hf : rises f)
    (w : Window) (q : ℕ) (v : validState w q) (r : ℕ) :
    laterCost f (endRates w q) r ≤ laterCost f (broadRates (q-w.k)) r := by
  unfold broadRates
  split
  · exact raiseAll hf _ _ (lengthRates w q v) (endRatesOK _ _) r
  let L := List.replicate (min w.tz w.z) 8
  let X := List.replicate (w.z-min w.tz w.z) 4
  let Z := List.replicate (q-w.k-w.x-w.y-w.z) (if w.z=4 then 4 else 1)
  have a := v.2.2.2
  have t := v.2.2.1.2.1
  have p : (X++L++Z).Perm (L++(X++Z)) := by
    rw [←List.append_assoc]
    exact (List.perm_append_comm).append_right Z
  have u (s) : laterCost f (X++L++Z) s ≤ laterCost f (broadList (q-w.k) 2) s := by
    rw [laterPerm f p]
    apply broadListHigh hf
    · simp only [X,L,Z,List.length_replicate,List.length_append];omega
    · simp only [L,List.length_replicate];omega
    · intro i h;simp only [L,List.mem_replicate] at h;omega
    intro i h
    simp only [X,Z,List.mem_append,List.mem_replicate] at h
    split_ifs at h <;> omega
  change laterCost f (List.replicate (if w.ty=2 then 1 else 0) 16 ++ X ++ L ++ Z) r ≤ _
  by_cases y : w.ty=2
  · simp only [if_pos y,List.replicate_succ,List.replicate_zero,List.cons_append,List.nil_append]
    exact laterRaise hf (broadListOK _ _) le_rfl le_rfl u r
  simp only [if_neg y,List.replicate_zero,List.nil_append]
  exact (u r).trans (upperExtra hf (broadListOK _ _) _ _)
#print axioms raiseTail
end

section
def capNum (w : Window) (q : ℕ) (i j : Bool) :=
  if i then (pairInteger w q).toNat * chargeInt w.k true (endRates w q) 0
  else if j then 2048^2 * chargeInt w.k false (endRates w q) 0 else 0
def capDen (w : Window) (q : ℕ) := 2048^2 * chargeDen (endRates w q)
theorem capGuard (w : Window) (q : ℕ) (h : validState w q) (i j : Bool)
    (v : 0 ≤ pairInteger w q) :
    terminal q i j w ≤ (capNum w q i j : ℚ)/capDen w q := by
  have p := capPrice w q h i
  simp only [terminal,avg,Fintype.sum_bool,Fintype.card_bool,Nat.cast_ofNat,
    capNum,capDen,factorInteger]
  cases i
  · cases j
    · simp
    simp only [Bool.false_eq_true,if_false,if_true,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    exact p.trans_eq (by ring)
  have cv : ((pairInteger w q).toNat:ℚ) = (pairInteger w q:ℚ) := by
    rw [←Int.cast_natCast, Int.toNat_of_nonneg v]
  simp only [if_true,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,cv]
  have a : (0:ℚ) ≤ pairInteger w q := by exact_mod_cast v
  have z := mul_le_mul_of_nonneg_left p (div_nonneg a (by norm_num : (0:ℚ) ≤ 2048^2))
  exact le_trans (le_of_eq (by ring)) (z.trans_eq (by ring))

theorem capValid (w : Window) (q : ℕ) (h : validState w q) (i j : Bool)
    (v : 0 ≤ pairInteger w q) (s a : ℕ) (hs : 0<s)
    (p : capNum w q i j * s ≤ a * capDen w q) :
    totalInt w q i j * (s:ℤ) ≤ (a:ℤ)*totalDen q := by
  have z : 0 < totalDen q := by unfold totalDen baseEnd;positivity
  have y : 0 < capDen w q := by have := chargePos (endRates w q);unfold capDen;positivity
  have e := capGuard w q h i j v
  have l : terminal q i j w ≤ (a:ℚ)/s := by
    apply e.trans
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast p
  rw [totalEq w q h,div_le_div_iff₀ (by positivity) (by positivity)] at l
  exact_mod_cast l
#print axioms capValid
end

section
def guardCluster (a n t : ℕ) : List Status :=
  let m := min t n
  let v := if t=2 then 1 else 0
  List.replicate (n-m) (fictive a 1) ++ List.replicate (m-v) (fictive a 2) ++
    List.replicate v (fictive a 4)

def offline (w : Window) (q : ℕ) : List Status :=
  List.replicate w.x (fictive 1 1) ++ guardCluster 2 w.y w.ty ++ guardCluster 3 w.z w.tz ++
    List.replicate (q-w.k-w.x-w.y-w.z) (reserveStatus w)

theorem massEq (w : Window) (q : ℕ) (f : Status → ℕ) (h : f .centered = 0) :
    massUnit w q f = ((offline w q).map f).sum := by
  simp only [massUnit,totalView,blockProduct,palette,offline,guardCluster,h,List.sum_replicate,List.map_append,List.map_replicate,List.sum_append,toAdd_mul,toAdd_pow,toAdd_ofAdd,nsmul_eq_mul]
  <;> ring

theorem sizeOffline (w : Window) (q : ℕ) (h : validState w q) :
    (offline w q).length=q-w.k := by
  have a := h.2.1
  have b := h.2.2.1
  have c := h.2.2.2
  unfold within at a b
  simp only [offline,guardCluster,List.length_append,List.length_replicate]
  split_ifs <;> omega

theorem offlineBound (w : Window) (q : ℕ) :
    ∀ s ∈ offline w q, endUnit s ≤ 8 := by
  intro s hs
  simp only [offline,guardCluster,List.mem_append,List.mem_replicate] at hs
  unfold reserveStatus at hs
  skip <;> rcases hs with (((h|((h|h)|h))|((h|h)|h))|h) <;>
    rw [h.2] <;> first | decide | split <;> decide

theorem orderedLimits (L : List Status) (v : ∀ s ∈ L,endUnit s ≤ 8) :
    let x := ((L.map endUnit).sum : ℤ)
    let y := ((L.map (fun s => endUnit s^2)).sum : ℤ)
    x ≤ 8*(L.length:ℤ) ∧ 0 ≤ x^2-y ∧ x^2-y ≤ 64*(L.length:ℤ)*(L.length-1:ℤ) := by
  induction L with
  | nil => simp
  | cons s L ih =>
    obtain ⟨a,b,c⟩ := ih (fun t ht => v t (List.mem_cons_of_mem s ht))
    have d : (endUnit s:ℤ) ≤ 8 := by exact_mod_cast v s (by simp)
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_pow,Nat.cast_one]
    have e := mul_le_mul d a (by positivity) (by norm_num)
    constructor
    · omega
    constructor <;> nlinarith [mul_nonneg (Int.natCast_nonneg (endUnit s)) (Int.natCast_nonneg (L.map endUnit).sum)]

theorem pairBounds (w : Window) (q : ℕ) (h : validState w q) :
    0 ≤ pairInteger w q ∧ pairInteger w q ≤ 64*((q-w.k:ℕ):ℤ)*(((q-w.k:ℕ):ℤ)-1) := by
  have y := (orderedLimits _ (offlineBound w q)).2
  rw [sizeOffline w q h] at y
  rw [pairInteger,massEq _ _ _ (by rfl),massEq _ _ _ (by rfl)]
  exact y
#print axioms pairBounds
end

def riseDiv (a d : ℕ) := (a+d-1)/d
theorem riseDiv_le (a d : ℕ) (h : 0<d) : a ≤ riseDiv a d * d := by
  have e := Nat.div_add_mod (a+d-1) d
  have z := Nat.mod_lt (a+d-1) h
  rw [riseDiv,mul_comm]
  omega

def capList (w : Window) (q : ℕ) (wide : Bool) :=
  if wide then broadRates (q-w.k) else endRates w q
def capMult (w : Window) (q : ℕ) (wide i j : Bool) :=
  if i then (if wide then 64*(q-w.k)*(q-w.k-1) else (pairInteger w q).toNat)
  else if j then 2048^2 else 0
def endVal (k g : ℕ) (i : Bool) (L : List ℕ) : ℚ :=
  (g:ℚ)/2048^2 * ((chargeInt k i L 0:ℚ)/chargeDen L)
def guardBill (q s : ℕ) (wide : Bool) : Bill := fun i j w =>
  let L := capList w q wide
  let g := capMult w q wide i j
  riseDiv (g*chargeInt w.k i L 0*s) (2048^2*chargeDen L)

theorem guardBillFlat (q s : ℕ) : flat (guardBill q s) := by intro i j w; rfl

theorem capMultLe (w : Window) (q : ℕ) (h : validState w q) (i j : Bool) :
    capMult w q false i j ≤ capMult w q true i j := by
  cases i
  · exact le_rfl
  have z := (pairBounds w q h).2
  have e : (((q-w.k:ℕ):ℤ)-1) ≤ ((q-w.k-1:ℕ):ℤ) := by omega
  have a := z.trans (mul_le_mul_of_nonneg_left e (by positivity))
  have v := (pairBounds w q h).1
  change (pairInteger w q).toNat ≤ 64*(q-w.k)*(q-w.k-1)
  have u : pairInteger w q ≤ ((64*(q-w.k)*(q-w.k-1):ℕ):ℤ) := by exact_mod_cast a
  omega

theorem tailLe (w : Window) (q : ℕ) (i : Bool) (h : validState w q) :
    (chargeInt w.k i (endRates w q) 0 : ℚ)/chargeDen (endRates w q) ≤
      (chargeInt w.k i (broadRates (q-w.k)) 0 : ℚ)/chargeDen (broadRates (q-w.k)) := by
  rw [←loopInt _ _ _ (endRatesOK w q),←loopInt _ _ _ (broadRatesOK _)]
  exact raiseTail (risingCell _ _) _ _ h _

theorem capEnd (w : Window) (q : ℕ) (h : validState w q) (wide i j : Bool) :
    terminal q i j w ≤ endVal w.k (capMult w q wide i j) i (capList w q wide) := by
  have z := capGuard w q h i j (pairBounds w q h).1
  have v : terminal q i j w ≤ endVal w.k (capMult w q false i j) i (endRates w q) := by
    apply z.trans_eq
    unfold endVal capMult capNum capDen
    cases i <;> cases j <;> simp <;> ring
  cases wide
  · exact v
  exact v.trans (mul_le_mul (div_le_div_of_nonneg_right (Nat.cast_le.mpr (capMultLe w q h i j)) (by norm_num))
    (tailLe w q i h) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (div_nonneg (Nat.cast_nonneg _) (by norm_num)))

theorem endChecked (q s : ℕ) (hs : 0<s) (wide i j : Bool) (w : Window) (h : validState w q) :
    totalInt w q i j * (s:ℤ) ≤ (guardBill q s wide i j w:ℤ)*totalDen q := by
  have z : 0 < totalDen q := by unfold totalDen baseEnd;positivity
  let L := capList w q wide
  let g := capMult w q wide i j
  have y : 0<2048^2 * (chargeDen L:ℚ) := by have := chargePos L;positivity
  have v := riseDiv_le (g*chargeInt w.k i L 0*s) (2048^2*chargeDen L)
    (Nat.mul_pos (by decide) (chargePos L))
  have l : terminal q i j w ≤ (guardBill q s wide i j w:ℚ)/s := by
    apply (capEnd w q h wide i j).trans
    rw [endVal,div_mul_div_comm,div_le_div_iff₀ y (by positivity)]
    exact_mod_cast v
  rw [totalEq w q h,div_le_div_iff₀ (by positivity) (by positivity)] at l
  exact_mod_cast l
#print axioms endChecked
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
