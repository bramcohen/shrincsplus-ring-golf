import Alias29ContactsPairLastTerms
import Alias29ContactsPairCharged
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
noncomputable section
set_option maxHeartbeats 1750000
set_option maxRecDepth 11500
section
section
section
open Contacts Paths Finset
open scoped Classical
abbrev Bill := Bool → Bool → Window → ℕ
def bill (s : ℕ) (B : Bill) : Scalar := fun i j w => (B i j w:ℚ) / s
def invoice (m : Mask) (P T : ℕ) (F : ℕ → ℕ) :=
  if m.Nonempty then (P+T)*F 2 else 8*T*F 0 + 4*(P-T)*F 1

theorem invoiceEq (m : Mask) (P T s : ℕ) (F : ℕ → ℕ) :
    allocation m P T (fun a => (F a:ℚ)/s) = (invoice m P T F:ℚ)/s := by
  unfold allocation invoice
  split <;> simp only [Nat.cast_add,Nat.cast_mul]
  all_goals simp only [Nat.cast_mul,Nat.cast_ofNat,add_div,mul_div_assoc]

def subtotal (u b q : ℕ) (w : Window) (i j : Bool) (n : Bool → ℕ) (B : Bill) (coarse : Bool) :=
  ∑ d : Mask, let m := needMask i d
    ∑ t ∈ range (populationSize w.k n+1),
      invoice m (coefficient u b w.k n m d coarse false t) (coefficient u b w.k n m d coarse true t)
        (fun a => B (pending d) (paid j d) (advanceWindow w q (populationSize w.k n) t a))

def costUnit (b r : ℕ) := 8*(16*radix b)^(r+1)
theorem unitCast (b k : ℕ) (n : Bool → ℕ) :
    8*commonUnit b k n = (costUnit b (populationSize k n):ℚ) := by
  simp only [commonUnit,costUnit,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_succ,mul_pow]
  ring

theorem invoiceUpper (u b q s : ℕ) (w : Window) (i j : Bool) (n : Bool → ℕ) (B : Bill) (coarse : Bool) :
    shared u b q w i j n (bill s B) ≤ (subtotal u b q w i j n B coarse:ℚ) /
      (costUnit b (populationSize w.k n):ℚ) / s := by
  simp only [shared,subtotal,Nat.cast_sum,sum_div]
  apply sum_le_sum
  intro d _
  let V (a t : ℕ) := bill s B (pending d) (paid j d) (advanceWindow w q (populationSize w.k n) t a)
  apply le_trans (envelopeUpper u b w.k n (needMask i d) d coarse V (by intro a t;unfold V bill;positivity))
  simp only [envelope,tagged,V,bill,invoiceEq,unitCast,sum_div]
  apply le_of_eq
  apply sum_congr rfl
  intro t _
  ring
#print axioms invoiceUpper
end

section
open Contacts Paths Finset _root_.Alias29.Radix
open scoped Classical
variable (u b q s : ℕ) (w : Window) (i j : Bool) (B : Bill) (cut : ℕ)
def lanes (e l : ℕ) (x : Bool) := if x then l else e
def scheduleAt (e l : ℕ) :=
  if w.k+w.x+e+l ≤ q then
    (subtotal u b q w i j (lanes e l) B (decide (cut≤w.k+e+l)):ℚ) /
      costUnit b (w.k+e+l) / s
  else 0
def subtotalAt (e l : ℕ) :=
  if w.k+w.x+e+l ≤ q then
    subtotal u b q w i j (lanes e l) B (decide (cut≤w.k+e+l)) *
      (den u b)^(q-(e+l)) * (16*radix b)^(q-(w.k+e+l))
  else 0
def rowNat :=
  ∑ n ∈ range ((q+1)^2), unpack (capBase w u b q) (capCode w u b q) n *
    subtotalAt u b q w i j B cut (n%(q+1)) (n/(q+1))
def rowDen := (den u b)^q * costUnit b q

theorem scaled (hd : 0<den u b) (e l a : ℕ) :
    (a:ℚ)/(den u b:ℚ)^(e+l) * scheduleAt u b q s w i j B cut e l =
      ((a * subtotalAt u b q w i j B cut e l:ℕ):ℚ) / rowDen u b q / s := by
  unfold scheduleAt subtotalAt
  split
  · rename_i h
    have x := (limits b).1
    have hy : (den u b:ℚ)^q = (den u b:ℚ)^(q-(e+l))*(den u b:ℚ)^(e+l) := by
      rw [←pow_add,Nat.sub_add_cancel (by omega)]
    have hz : (16*(radix b:ℚ))^(q+1) =
        (16*(radix b:ℚ))^(q-(w.k+e+l))*(16*(radix b:ℚ))^(w.k+e+l+1) := by
      rw [←pow_add,show q-(w.k+e+l)+(w.k+e+l+1)=q+1 by omega]
    simp only [rowDen,costUnit,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,hy,hz]
    by_cases z : s=0
    · simp [z]
    field_simp
  simp

theorem scaledRow (hd : 0<den u b) :
    row q (capBase w u b q) (capCode w u b q) (den u b) (scheduleAt u b q s w i j B cut) =
      (rowNat u b q w i j B cut:ℚ) / rowDen u b q / s := by
  simp only [row,rowNat,Nat.cast_sum,sum_div]
  apply sum_congr rfl
  intro n _
  exact scaled u b q s w i j B cut hd _ _ _
#print axioms scaledRow
end

open Contacts Paths Finset
open scoped Classical
variable {u q s : ℕ} (cut : ℕ) (B : ℕ → Bill)
def allPrices (u q s : ℕ) (cut : ℕ) (B : ℕ → Bill) : Schedule :=
  fun b i j w => scheduleAt u b q s w i j (B (b+1)) cut

structure Ledger (u q s cut : ℕ) (B : ℕ → Bill) : Prop where
  terminal : ∀ i j w, validState w q → Paired.terminal q i j w ≤ bill s (B 11) i j w
  rows : ∀ b, b<11 → ∀ i j w, validState w q →
    rowNat u b q w i j (B (b+1)) cut ≤ B b i j w * rowDen u b q

theorem ledgerCertificate (hu : Width u) (h : Ledger u q s cut B) :
    Certificate u q (fun b => bill s (B b)) (allPrices u q s cut B) := by
  constructor
  · intro b hb i j w v e l
    unfold allPrices scheduleAt
    split <;> positivity
  · intro i j g w t
    have v := terminalBound t i j
    rw [Fintype.card_fin] at v
    exact v.trans (h.terminal _ _ _ (validFits t))
  · intro b hb i j g w t p a
    have m := maxLoad t a
    have r : populationSize w.k (load p) ≤ Fintype.card (Fin q) := by
      rw [Fintype.card_fin,populationSize];omega
    rw [sharedEq a t r,Fintype.card_fin,allPrices,scheduleAt,if_pos m]
    have z : lanes (load p false) (load p true)=load p := by funext d;cases d <;> rfl
    rw [z]
    exact invoiceUpper _ _ _ _ _ _ _ _ _ _
  intro b hb i j w v
  have hd := (validUnit hu hb).1
  rw [allPrices,scaledRow _ _ _ _ _ _ _ _ _ hd,bill]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have y := (limits b).1
  have z : 0 < rowDen u b q := by unfold rowDen costUnit; positivity
  rw [div_le_iff₀ (by exact_mod_cast z : 0 < (rowDen u b q:ℚ))]
  exact_mod_cast h.rows b hb i j w v

def firstSum (u q : ℕ) (seen : Bool) (B : Bill) :=
  ∑ k ∈ range (q+1), q.choose k * ((u-1)^(q-k) * B false seen (origin k))

theorem ledgerBill (k : Fin 3) (seen : Bool) (h : Ledger (Event.width k) q (2^192) cut B)
    (p : firstSum (Event.width k) q seen (B 0) ≤ proposed k.val q * (Event.width k)^q) :
    Checked k q seen := by
  apply checkedFrom k seen (ledgerCertificate cut B (widthOK k) h)
  have y : 0 < Event.width k := by
    have z := widthOK k
    rcases z with z|z|z <;> omega
  have e : starting (Event.width k) q seen (bill (2^192) (B 0)) =
      (firstSum (Event.width k) q seen (B 0):ℚ) / (Event.width k:ℚ)^q / (2:ℚ)^192 := by
    simp only [starting,firstSum,bill,Nat.cast_sum,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,sum_div]
    apply sum_congr rfl
    intro l _
    ring
  rw [e]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [div_le_iff₀ (by positivity)]
  exact_mod_cast p
#print axioms ledgerBill
end

open Contacts Paths Finset PhysicalRanks
open scoped Classical
variable (w : Window) (q : ℕ)
def totalInt (i j : Bool) : ℤ :=
  if i then pairInteger w q * (finalInt w q true true + finalInt w q true false)
  else if j then (2048:ℤ)^2 * (finalInt w q false true + finalInt w q false false) else 0
def totalDen : ℕ := 2048^2 * (baseEnd^q * 1020^2) * 2

theorem totalEq (h : validState w q) (i j : Bool) :
    terminal q i j w = (totalInt w q i j:ℚ)/totalDen q := by
  simp only [terminal,avg,Fintype.sum_bool,Fintype.card_bool,totalInt,totalDen,
    factorInteger,terminalInt w q h,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Int.cast_ite,Int.cast_mul,
    Int.cast_pow,Int.cast_add,Int.cast_ofNat,Int.cast_zero]
  cases i <;> cases j <;> norm_num <;> ring

theorem terminalQuote (h : validState w q) (i j : Bool) (s a : ℕ) (l : 0<s)
    (v : totalInt w q i j * (s:ℤ) ≤ (a:ℤ)*totalDen q) :
    terminal q i j w ≤ (a:ℚ)/s := by
  have e : 0 < totalDen q := by unfold totalDen baseEnd;positivity
  rw [totalEq w q h,div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast v

def StartCheck (k : Fin 3) (q cut : ℕ) (B : ℕ → Bill) (seen : Bool) :=
  (∀ i j w, validState w q → totalInt w q i j * (2:ℤ)^192 ≤ (B 11 i j w:ℤ)*totalDen q) ∧
  (∀ b, b<11 → ∀ i j w, validState w q →
    rowNat (Event.width k) b q w i j (B (b+1)) cut ≤ B b i j w * rowDen (Event.width k) b q) ∧
  firstSum (Event.width k) q seen (B 0) ≤ proposed k.val q * (Event.width k)^q

theorem finalCheck (k : Fin 3) (cut : ℕ) (B : ℕ → Bill) (seen : Bool) (h : StartCheck k q cut B seen) :
    Checked k q seen := by
  apply ledgerBill cut B k seen _ h.2.2
  refine ⟨?_,h.2.1⟩
  intro i j w v
  apply terminalQuote w q v i j _ _ (by positivity)
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using h.1 i j w v
#print axioms finalCheck
end

open Contacts Paths Finset
open scoped Classical
section
def liftTag (n t : ℕ) :=
  if 4 ≤ n then 2 else if 2 ≤ n then max 1 t else t
def promote (w : Window) : Window :=
  {w with tx := liftTag w.x w.tx, ty := liftTag w.y w.ty, tz := liftTag w.z w.tz}
def classCode (a t : ℕ) :=
  if a = 0 then 0 else if a = 1 then t+1 else if a = 2 then t+3 else if a = 3 then t+5 else 8
def classSize (j : ℕ) :=
  if j = 0 then 0 else if j ≤ 3 then 1 else if j ≤ 5 then 2 else if j ≤ 7 then 3 else 4
def classTag (j : ℕ) :=
  if j ≤ 3 then j-1 else if j ≤ 5 then j-3 else if j ≤ 7 then j-5 else 2

theorem promoteClass {a t : ℕ} (h : within a t) :
    let j := classCode a (liftTag a t)
    j<9 ∧ classSize j = a ∧ classTag j = liftTag a t := by
  rcases h with ⟨ha,ht,e⟩
  interval_cases a <;> interval_cases t <;> first | decide | exact (by have := e rfl;omega)

theorem classLift {n t : ℕ} (h : within n t) :
    within n (liftTag n t) ∧ budget t ≤ budget (liftTag n t) := by
  rcases h with ⟨ha,ht,e⟩
  unfold within; interval_cases n <;> interval_cases t <;> first | decide | exact (by have := e rfl;omega)

theorem Fits.promoteFits {q b : ℕ} {g : Fin q → Status} {w : Window}
    (h : Fits b g w) : Fits b g (promote w) := by
  have x := classLift h.capX
  have y := classLift h.capY
  have z := classLift h.capZ
  exact ⟨h.reach,h.k,h.x,h.y,h.z,fun t r => (h.tx t r).trans x.2,fun t r => (h.ty t r).trans y.2,
    fun t r => (h.tz t r).trans z.2,x.1,y.1,z.1,h.size⟩

theorem promote_twice (w : Window) : promote (promote w) = promote w := by
  have l (n t : ℕ) : liftTag n (liftTag n t) = liftTag n t := by
    unfold liftTag;split_ifs <;> omega
  simp [promote,l]

def recent (b : ℕ) (w : Window) : Prop :=
  (b=0 → w.x=0) ∧ (b≤1 → w.y=0) ∧ (b≤2 → w.z=0)
theorem recent_next {b q a i t : ℕ} {w : Window} (h : recent b w) :
    recent (b+1) (promote (advanceWindow w q a i t)) := by
  simp only [recent,promote,advanceWindow]
  rcases h with ⟨x,y,z⟩
  omega
#print axioms Fits.promoteFits
end

variable {H : Type} [Fintype H] [DecidableEq H]
  {b u : ℕ} {g : H → Status} {w : Window}
theorem compressExact (h : Fits b g w) (x : Bits 4) (i j : Bool) (p : Pick H)
    (v : weight g u b p ≠ 0) {F : Scalar} {L : Local H}
    (next : ∀ i j g v t,
      let W := advanceWindow w (Fintype.card H) (w.k+load p false+load p true) v t
      Fits (b+1) g W → L i j g ≤ F i j W) :
    panel g u b x L i j p ≤ oriented g u b x F w i j p := by
  apply sum_le_sum
  intro d _
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro l _
  apply sum_le_sum
  intro y _
  apply sum_le_sum
  intro z _
  simp only [quoteWord]
  split
  · rename_i e
    subst p
    have f : Flow b u g (picked y) :=
      ⟨h.reach,v,fun t => noIdle (y:=picked y t) (s:=g t) (u:=u) (f:=stencil b x)
        (l:=role l t) (List.get_mem ..),onlyFour y⟩
    have t := f.transition (actualFour y) h
    rw [moveCount h.reach f.idle,h.k] at t
    apply mul_le_mul_of_nonneg_left
    · exact mul_le_mul_of_nonneg_left (next _ _ _ _ _ t) (nonnegAvg _)
    apply prod_nonneg
    intro j _
    unfold basePrice;split <;> positivity
  exact le_rfl

#print axioms compressExact
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
