import Alias29ContactsPairPick
import Alias29Radix
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Paths Finset _root_.Alias29.Radix
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 11500

variable {H : Type} [Fintype H] [DecidableEq H]
def multipliers (ρ : H → Bool → ℕ) (j : H) : Option Bool → ℕ
  | none => 1
  | some d => ρ j d
def ticks (ρ : H → Bool → ℕ) (p : Pick H) :=
  ∏ j, multipliers ρ j (p j)
def address (q : ℕ) (p : Pick H) := load p false + (q+1)*load p true
def code (ρ : H → Bool → ℕ) (q R : ℕ) :=
  ∏ j, (1 + ρ j false * R + ρ j true * R^(q+1))

theorem packCode (ρ : H → Bool → ℕ) (q R : ℕ) :
    pack R (ticks ρ) (address q) = code ρ q R := by
  unfold pack address ticks code
  simp_rw [pow_add,pow_mul,←powers R (R^(q+1)),←prod_mul_distrib]
  rw [←Fintype.prod_sum (fun j d => multipliers ρ j d * token R (R^(q+1)) d)]
  apply prod_congr rfl
  intro j _
  rw [Fintype.sum_option,Fintype.sum_bool]
  simp [token,multipliers]
  ring

theorem loadMax (p : Pick H) (d : Bool) : load p d ≤ Fintype.card H := card_le_univ _

theorem addrMax (q : ℕ) (h : Fintype.card H ≤ q) (p : Pick H) :
    address q p < (q+1)^2 := by
  have t := Nat.mul_le_mul_left (q+1) ((loadMax p true).trans h)
  have v := (loadMax p false).trans h
  unfold address;nlinarith

theorem getCode (ρ : H → Bool → ℕ) (q R : ℕ) (h : Fintype.card H ≤ q)
    (s : (∏ j, (1+ρ j false+ρ j true)) < R) (n : ℕ) (l : n<(q+1)^2) :
    unpack R (code ρ q R) n = atDegree (ticks ρ) (address q) n := by
  rw [←packCode]
  apply recover _ _ _ _ (addrMax q h) _ n l
  have y := packCode ρ q 1
  simp only [pack,code,one_pow,mul_one] at y
  rwa [y]

theorem activeCount (p : Pick H) (D : ℚ) :
    (∏ j, if p j=none then 1 else D) = D^(load p false + load p true) := by
  rw [pow_add,←powers D D]
  apply prod_congr rfl
  intro j _
  cases p j with
  | none => simp [token]
  | some a => cases a <;> simp [token]

theorem priceTicks (ρ : H → Bool → ℕ) (D : ℕ) (s : 0<D)
    (g : H → Status) (u b : ℕ)
    (e : ∀ j d, sideRate (g j) u b (some d) * D ≤ ρ j d) (p : Pick H) :
    weight g u b p ≤ (ticks ρ p:ℚ) / (D:ℚ)^(load p false + load p true) := by
  rw [le_div_iff₀ (by positivity),←activeCount,weight,←prod_mul_distrib,ticks,Nat.cast_prod]
  apply prod_le_prod
  · intro j _;apply mul_nonneg (rateNonneg ..);split <;> positivity
  intro j _
  cases p j with
  | none => simp [sideRate,multipliers]
  | some d => simpa [multipliers] using e j d

#print axioms getCode
#print axioms priceTicks
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
