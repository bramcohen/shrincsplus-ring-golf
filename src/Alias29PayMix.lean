import Alias29PayGrid
namespace Short2755.Primary.RootGame.Alias29.Reentry.Frame
open Finset Paths _root_.Alias29
open scoped Classical
noncomputable section
set_option maxHeartbeats 2700000
set_option maxRecDepth 16000
variable {H : Type} [Fintype H] [DecidableEq H]
variable (b s k a c : ℕ) (e : H ≃ Groups k a c)
local notation "P" => (fun m j => profiles s m k a c (e j))
def withMarks (b : ℕ) (f : ℕ → Fin 12 → ℚ) (g : ℕ → ℚ) (r : ℚ) : Reward :=
  fun i n h => gridPay b f i n h + r * ∑ d ∈ Icc 1 3, slotPay d g i n h

def markCost (b s k a c : ℕ) (g : ℕ → ℚ) :=
  ∑ d ∈ Icc 1 3, columnSum Paths.base (FastRows.markValue b s d k a c FastRows.base).toNat
    (k+a+c) g

def tableCost (b s m k a c : ℕ) (f : ℕ → Fin 12 → ℚ) :=
  gridSum (FastRows.code b s m k a c).toNat (k+a+c) f

theorem chargeMarks (l : H → List Atom) (f : ℕ → Fin 12 → ℚ) (g : ℕ → ℚ) (r : ℚ) :
    activeBill b l (withMarks b f g r) =
      activeBill b l (gridPay b f) + r * ∑ d ∈ Icc 1 3, activeBill b l (slotPay d g) := by
  simp only [activeBill,withMarks,mul_add,sum_add_distrib]
  rw [sum_comm (s:=Icc 1 3),mul_sum]
  congr 1
  apply sum_congr rfl
  intro z _
  rw [← mul_sum]
  ring

theorem mixTotal (hs : s ≤ 4) (ht : k+a+c ≤ 6)
    (f : ℕ → ℕ → Fin 12 → ℚ) (g : ℕ → ℚ) :
    combo b P true (fun h => withMarks b (f h) g (if h=0 then 1 else 2)) =
    tableCost b s 0 k a c (f 0) +
      (tableCost b s 2 k a c (f 1) - tableCost b s 0 k a c (f 1))/2 +
      markCost b s k a c g := by
  have m : (∑ d ∈ Icc 1 3, activeBill b (P 2) (slotPay d g)) = markCost b s k a c g := by
    apply sum_congr rfl
    intro d hd
    have := mem_Icc.mp hd
    exact slotTotal b s k a c e hs d ⟨this.1,by omega⟩ ht g
  simp only [combo,if_true,if_false,one_ne_zero,chargeMarks,m,tableCost,
    gridTotal b s 0 k a c e hs (Or.inl rfl) ht,gridTotal b s 2 k a c e hs (Or.inr rfl) ht]
  ring
theorem clearedTotal (hs : s ≤ 4) (ht : k+a+c ≤ 6) (g : ℕ → ℚ) :
    combo b P false (fun _ => slotPay 4 g) =
      columnSum Paths.base (FastRows.markValue b s 4 k a c FastRows.base).toNat (k+a+c) g := by
  exact slotTotal b s k a c e hs 4 (by constructor <;> decide) ht g

theorem looseTotal (hs : s ≤ 4) (ht : k+a+c ≤ 28) (g : ℕ → ℚ) :
    combo b P false (fun _ => grossPay g) =
      columnSum largeBase (overflow b s k a c largeBase) (k+a+c) g := by
  exact grossTotal b s k a c e hs ht g
#print axioms mixTotal
#print axioms clearedTotal
#print axioms looseTotal
end
end Short2755.Primary.RootGame.Alias29.Reentry.Frame
