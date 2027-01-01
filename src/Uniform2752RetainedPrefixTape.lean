import Uniform2752RetainedPrefix
import Uniform2752LargeSweepTapeDrop

/-! Conditional tape law for an exact initial center set. The
off-center owner is uniform on the other u−1 owners. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Prefix
open Finset Contacts Donor
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

inductive Last where
  | fresh
  | released (date site : ℕ)

variable {L : Type} {u : ℕ} (hw : u ≤ 2049) (o : Fin u) (B : Finset L)

def unitMass (l : L) : ℚ :=
  if l ∈ B then 1 else 1 / ((u-1 : ℕ) : ℚ)

def tapeBound (l : L) : Last → Finset (Tape45 u) → ℚ → Prop
  | .fresh, D, M => l ∉ B ∧ M = 1 ∧ ∀ y ∈ D, y.1 ≠ o
  | .released s z, D, M =>
    (∀ y ∈ D, ((walk45 hw y).site s).val = z) ∧
      TapeCap (walk45 hw) (fun _ => unitMass (u := u) B l / 2^45) (fun _ => ()) D 45 s M

theorem fresh_total (l : L) (D : Finset (Tape45 u)) (outside : l ∉ B)
    (off : ∀ y ∈ D, y.1 ≠ o) :
    (∑ _ ∈ D, unitMass (u := u) B l / 2^45) ≤ 1 := by
  have sub : D ⊆ ((univ : Finset (Fin u)).erase o) ×ˢ (univ : Finset (Reentry.Bits 45)) :=
    fun y hy => mem_product.mpr ⟨mem_erase.mpr ⟨off y hy,mem_univ _⟩,mem_univ _⟩
  rw [unitMass,if_neg outside,sum_const,nsmul_eq_mul]
  refine le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card sub))
    (by positivity)) ?_
  rw [card_product,card_erase_of_mem (mem_univ o),card_univ,card_univ,Fintype.card_fin,
    bitCount,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  rw [mul_assoc,mul_div_cancel₀ _ (by positivity),← div_eq_mul_one_div]
  exact div_self_le_one _

def tapeLaw : Law L (Tape45 u) Last where
  μ l _ := unitMass (u := u) B l / 2^45
  pos l _ := by unfold unitMass; split <;> positivity
  cap := tapeBound hw o B
  restrict l d M D E sub h := by
    cases d with
    | fresh => exact ⟨h.1,h.2.1,fun y hy => h.2.2 y (sub hy)⟩
    | released s z => exact ⟨fun y hy => h.1 y (sub hy),
        fun V hv same => h.2 V (hv.trans sub) same⟩
  total l d M D h := by
    cases d with
    | fresh => exact (fresh_total o B l D h.1 h.2.2).trans_eq h.2.1.symm
    | released s z => exact tape_total h.2

def initial (l : L) := if l ∈ B then Last.released 0 o.val else Last.fresh

theorem start (l : L) (D : Finset (Tape45 u)) (same : ∀ y ∈ D, y.1 = o ↔ l ∈ B) :
    (tapeLaw hw o B).cap l (initial o B l) D 1 := by
  by_cases h : l ∈ B
  · rw [initial,if_pos h]
    refine And.intro (fun y hy => congrArg Fin.val ((same y hy).mpr h)) ?_
    intro V sub common
    have one : unitMass (u := u) B l = 1 := if_pos h
    simp only [one]
    exact initial45 hw (le_refl _) D 1 zero_le_one V sub fun x hx y hy =>
      ⟨((same x (sub hx)).mpr h).trans ((same y (sub hy)).mpr h).symm,(common x hx y hy).2⟩
  rw [initial,if_neg h]
  exact ⟨h,rfl,fun y hy eq => h ((same y hy).mp eq)⟩

#print axioms fresh_total
#print axioms start
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Prefix
