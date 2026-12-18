import Alias29ContactsPhysicalRun
import Alias29PayPolicy
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 9500

abbrev Strip (H : Type) := (i : Fin 11) → H → Fin (radix i.val)
variable {H : Type} [Fintype H] [DecidableEq H]

def swapRank (i : Fin 11) : Strip H × (H → Fin (radix i.val)) ≃
    Strip H × (H → Fin (radix i.val)) where
  toFun y := (Function.update y.1 i y.2,y.1 i)
  invFun y := (Function.update y.1 i y.2,y.1 i)
  left_inv y := by simp
  right_inv y := by simp

def avg {A : Type} [Fintype A] (f : A → ℚ) := (∑ a, f a) / Fintype.card A

theorem avgConst {A : Type} [Fintype A] [Nonempty A] (m : ℚ) : avg (fun _ : A => m) = m := by
  have h : 0 < (Fintype.card A:ℚ) := by exact_mod_cast Fintype.card_pos
  rw [avg,sum_const,card_univ,nsmul_eq_mul,mul_div_cancel_left₀ _ h.ne']

theorem stripSplit (i : Fin 11) (f : Strip H → ℚ) :
    avg f = (∑ z : H → Fin (radix i.val), avg (fun y => f (Function.update y i z))) /
      (radix i.val:ℚ)^Fintype.card H := by
  have h : 0 < (radix i.val:ℚ) := by exact_mod_cast (Paths.limits i.val).1
  have e := Equiv.sum_comp (swapRank (H:=H) i) (fun a => f a.1)
  simp only [Fintype.sum_prod_type,sum_const,card_univ,Fintype.card_fun,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,←mul_sum] at e
  rw [sum_comm] at e
  unfold avg
  change (∑ z : H → Fin (radix i.val), ∑ y : Strip H, f (Function.update y i z)) = _ at e
  rw [←sum_div,e,mul_div_assoc,mul_div_cancel_left₀ _ (by positivity)]

variable (p : H → Path) (v : Word44)

def column (y : Strip H) (b : ℕ) :=
  if h : b<11 then directionFrame p (fromRoute v) b (y ⟨b,h⟩)
  else directionFrame p (fromRoute v) b (fun _ => ⟨0,(Paths.limits b).1⟩)

def future (b : ℕ) (y : Strip H) :=
  (List.range' b (11-b)).map (column p v y)

omit [DecidableEq H] in
theorem futureStep (i : Fin 11) (y : Strip H) (z : H → Fin (radix i.val)) :
    future p v i.val (Function.update y i z) =
      directionFrame p (fromRoute v) i.val z :: future p v (i.val+1) y := by
  rw [future,show 11-i.val=11-(i.val+1)+1 by omega,List.range'_succ,List.map_cons]
  congr 1
  · simp [column,i.isLt]
  apply List.map_congr_left
  intro j h
  have q := List.mem_range'.mp h
  have l : j < 11 := by omega
  have d : (⟨j,l⟩:Fin 11) ≠ i := by intro e;have := congrArg Fin.val e;dsimp at this;omega
  simp [column,l,d]

def score (m d x : ℚ) (b lane : ℕ) (y : Strip H) :=
  Lanes.pay m d x (future p v b y) (if fullFrom p (fromRoute v) b then lane else 0)

def balance (m d x : ℚ) (b lane : ℕ) := avg (score p v m d x b lane)

variable {m d x : ℚ} (hm : 0 ≤ m) (hd : 0 ≤ d) (hx : 0 ≤ x)
include hm hd hx

theorem lanePos (l : List Lanes.Frame) (i : ℕ) : 0 ≤ Lanes.pay m d x l i := by
  have h := Lanes.massPos l
  have a := mul_nonneg hx h
  unfold Lanes.pay
  split
  · positivity
  have g : 0 ≤ d * Lanes.factor i * 2^Lanes.cost l := by unfold Lanes.factor;positivity
  have z := spec hm g a
  exact add_nonneg (mul_nonneg hm (sub_nonneg.mpr z.2.1)) (mul_nonneg g (sq_nonneg _))

theorem balancePos (b lane : ℕ) : 0 ≤ balance p v m d x b lane := by
  rw [balance,avg]
  exact div_nonneg (sum_nonneg fun _ _ => lanePos hm hd hx _ _) (by positivity)

#print axioms stripSplit
#print axioms futureStep
#print axioms balancePos
end
end Short2755.Primary.RootGame.Alias29.Reentry
