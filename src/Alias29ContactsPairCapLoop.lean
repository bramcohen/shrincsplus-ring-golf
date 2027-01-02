import Alias29ContactsPairLastTerms
import Alias29ContactsPairInnerFormula
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Finset PhysicalRanks Contacts
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 11000
section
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
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
