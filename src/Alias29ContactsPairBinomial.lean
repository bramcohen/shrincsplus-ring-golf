import Alias29ContactsPairDegrees
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Paths Finset _root_.Alias29.Radix
open scoped Classical
noncomputable section
set_option maxHeartbeats 1550000
set_option maxRecDepth 11000

variable {H : Type} [Fintype H] [DecidableEq H] (ρ : H → Bool → ℕ)
def countPoint (E L : ℕ) := ∏ j, (1+ρ j false * E + ρ j true * L)
def addressAt (x y : ℕ) (p : Pick H) := x*load p false + y*load p true
theorem packPoint (R x y : ℕ) :
    pack R (ticks ρ) (addressAt x y) = countPoint ρ (R^x) (R^y) := by
  unfold pack addressAt ticks countPoint
  simp_rw [pow_add,pow_mul,←powers (R^x) (R^y),←prod_mul_distrib]
  rw [←Fintype.prod_sum (fun j d => multipliers ρ j d * token (R^x) (R^y) d)]
  apply prod_congr rfl
  intro j _
  rw [Fintype.sum_option,Fintype.sum_bool]
  simp [token,multipliers]
  ring

theorem pointCoeff (R x y : ℕ) (v : countPoint ρ 1 1 < R) (n : ℕ) :
    unpack R (countPoint ρ (R^x) (R^y)) n = atDegree (ticks ρ) (addressAt x y) n := by
  rw [←packPoint]
  refine recover _ _ _ (n+x*Fintype.card H+y*Fintype.card H+1) ?_ ?_ _ (by omega)
  · intro p
    have a := Nat.mul_le_mul_left x (loadMax p false)
    have b := Nat.mul_le_mul_left y (loadMax p true)
    unfold addressAt;omega
  have h := packPoint ρ 1 0 0
  simp only [pack,one_pow,mul_one] at h
  rwa [h]

theorem singleBand {q R : ℕ} (s : Fintype.card H ≤ q) (v : countPoint ρ 1 1 < R)
    {d e : ℕ} (h : d ≤ q) (a : e ≤ d) :
    unpack R (code ρ q R) (slotIndex q d e) =
      ∑ p : Pick H, if load p false + load p true = d ∧ load p false=e then ticks ρ p else 0 := by
  obtain ⟨t,u,b⟩ := slotBounds q d e a h
  have m : (∏ j, (1+ρ j false+ρ j true)) < R := by simpa [countPoint] using v
  rw [getCode _ _ _ s m _ t,atDegree,sum_filter]
  apply sum_congr rfl
  intro p _
  have z : load p false<q+1 := by have := (loadMax p false).trans s;omega
  have eq : address q p=slotIndex q d e ↔ load p false + load p true=d ∧ load p false=e := by
    constructor
    · intro y
      rw [←y,address,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt z] at u
      rw [←y,address,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt z] at b
      omega
    rintro ⟨rfl,rfl⟩
    simp [address,slotIndex]
  simp only [eq]
#print axioms singleBand
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
