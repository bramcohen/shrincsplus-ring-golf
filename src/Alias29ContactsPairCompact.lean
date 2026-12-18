import Alias29ContactsPairUniform
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Paths Finset _root_.Alias29.Radix
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 10800
section
variable (u b q s D R Z : ℕ) (w : Window) (i j : Bool) (B : ℕ → Bill) (cut : ℕ)
def fusedSub (e l : ℕ) :=
  if w.k+w.x+e+l ≤ q then
    subtotal u b q w i j (lanes e l) (B (e+l)) (decide (cut≤w.k+e+l)) *
      D^(q-(e+l)) * (16*radix b)^(q-(w.k+e+l))
  else 0
def fusedRow :=
  ∑ n ∈ range ((q+1)^2), unpack R Z n *
    fusedSub u b q D w i j B cut (n%(q+1)) (n/(q+1))
def fusedDen := D^q * costUnit b q

theorem fusedOne (hd : 0<D) (e l a : ℕ) :
    (a:ℚ)/(D:ℚ)^(e+l) * scheduleAt u b q s w i j (B (e+l)) cut e l =
      ((a * fusedSub u b q D w i j B cut e l:ℕ):ℚ) / fusedDen b q D / s := by
  unfold scheduleAt fusedSub
  split
  · rename_i h
    have x := (limits b).1
    have hy : (D:ℚ)^q = (D:ℚ)^(q-(e+l))*(D:ℚ)^(e+l) := by
      rw [←pow_add,Nat.sub_add_cancel (by omega)]
    have hz : (16*(radix b:ℚ))^(q+1) =
        (16*(radix b:ℚ))^(q-(w.k+e+l))*(16*(radix b:ℚ))^(w.k+e+l+1) := by
      rw [←pow_add,show q-(w.k+e+l)+(w.k+e+l+1)=q+1 by omega]
    simp only [fusedDen,costUnit,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,hy,hz]
    by_cases z : s=0
    · simp [z]
    field_simp
  simp

theorem fusedRatio (hd : 0<D) :
    row q R Z D (fun e l => scheduleAt u b q s w i j (B (e+l)) cut e l) =
      (fusedRow u b q D R Z w i j B cut:ℚ) / fusedDen b q D / s := by
  simp only [row,fusedRow,Nat.cast_sum,sum_div]
  apply sum_congr rfl
  intro n _
  exact fusedOne u b q s D w i j B cut hd _ _ _
theorem fusedLe (hd : 0<D) (c : ℕ) (h : fusedRow u b q D R Z w i j B cut ≤ c * fusedDen b q D) :
    row q R Z D (fun e l => scheduleAt u b q s w i j (B (e+l)) cut e l) ≤ (c:ℚ)/s := by
  rw [fusedRatio u b q s D R Z w i j B cut hd]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have y := (limits b).1
  have z : 0 < fusedDen b q D := by unfold fusedDen costUnit; positivity
  rw [div_le_iff₀ (by exact_mod_cast z : 0 < (fusedDen b q D:ℚ))]
  exact_mod_cast h
#print axioms fusedLe
end
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
