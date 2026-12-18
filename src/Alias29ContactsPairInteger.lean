import Alias29ContactsPairInvoice
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Paths Finset _root_.Alias29.Radix
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 10800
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
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
