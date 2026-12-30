import HeavyHeadCaps2752

namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Direct
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open BandSites Columns
namespace Late
namespace View
variable (f : View) (b : Site) (i : Fin 9)

def skip := f.offset b - (i.val + 2)

def Inside (j : ℕ) := 0 < (j : ℤ) ∧ (j : ℤ) < size i.val

def Test (j : ℕ) :=
  f.Window b ∧ f.offset b = i.val + f.skip b i + 2 ∧ f.skip b i ≤ 9 ∧
    Inside i j ∧ reaches (1024+j) (f.skip b i + 1) (f.residue b)

def cell (j : ℕ) : ℚ :=
  if f.Test b i j then (2^(10-f.skip b i)-1)/2048 else 0

def allowance := f.interiorPart false b / 26 / 2048

theorem allowance_nn : 0 ≤ f.allowance b :=
  div_nonneg (div_nonneg (f.interior_nn false b) (by norm_num)) (by norm_num)

theorem cell_nn (j : ℕ) : 0 ≤ f.cell b i j := by
  unfold cell
  split
  · exact div_nonneg (sub_nonneg.mpr (one_le_pow₀ (by norm_num))) (by norm_num)
  exact le_rfl

def Located (a : Site) (j : ℕ) :=
  a.role = .first f.t i ∧ Inside i j ∧
    same (orient f.rev f.s a.point.val i.val) (1024+j)

theorem physical {a : Site} {j : ℕ} (p : f.Located i a j) :
    excess a b / 2048 ≤ f.cell b i j := by
  by_cases nz : excess a b = 0
  · rw [nz,zero_div]
    exact f.cell_nn b i j
  have own : a.role.root = some f.t := by rw [p.1,Role.root]
  obtain ⟨_,lo,hi⟩ := donor_window own nz
  have window : f.Window b := by
    simp only [Window,guard,decide_eq_true_eq,offset]
    omega
  have yes : Eligible a b := by
    by_contra bad
    exact nz (by rw [excess,if_neg bad])
  rw [excess,if_pos yes]
  obtain ⟨l,r,_,reach⟩ := yes
  have date : a.role.date = f.t.val + 1 + i.val := by rw [p.1,Role.date]
  have eq : f.offset b = i.val + f.skip b i + 2 := by unfold skip offset; omega
  have lag : b.role.date - a.role.date = f.skip b i + 1 := by unfold offset at eq; omega
  have test : f.Test b i j := by
    refine ⟨window,eq,by omega,p.2.1,?_⟩
    rw [lag] at reach
    have e := transfer p.2.2 reach
    rw [show i.val + (f.skip b i + 1) = f.offset b - 1 by omega] at e
    exact e
  rw [cell,if_pos test,lag,show 11-(f.skip b i+1) = 10-f.skip b i by omega]
end View

end Late
#print axioms Late.View.allowance_nn
#print axioms Late.View.cell_nn
#print axioms Late.View.physical
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Direct
