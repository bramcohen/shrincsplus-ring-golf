import Alias29ContactsDraw
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts PhysicalRanks Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 500000
set_option maxRecDepth 9000

theorem avgCongr {A B : Type} [Fintype A] [Fintype B] (e : A ≃ B) (f : A → ℚ) :
    avg f = avg (fun b => f (e.symm b)) := by
  rw [avg,avg,e.symm.sum_comp,Fintype.card_congr e]
theorem avgProd {A B : Type} [Fintype A] [Fintype B] (f : A × B → ℚ) :
    avg f = avg (fun a => avg (fun b => f (a,b))) := by
  unfold avg
  rw [Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,←sum_div]
  ring
theorem avgMono {A : Type} [Fintype A] {f g : A → ℚ} (le : ∀ a, f a ≤ g a) :
    avg f ≤ avg g := div_le_div_of_nonneg_right (sum_le_sum fun a _ => le a) (by positivity)
theorem avgPlus {A : Type} [Fintype A] (f g : A → ℚ) :
    avg (fun a => f a + g a) = avg f + avg g := by
  unfold avg
  rw [sum_add_distrib,add_div]
theorem avgSeries {A B : Type} [Fintype A] [Fintype B] (f : A → B → ℚ) :
    avg (fun a => ∑ b, f a b) = ∑ b, avg (fun a => f a b) := by
  unfold avg
  rw [sum_comm,sum_div]

variable (k : Fin 3) (H : Type)
abbrev PackedAll := (H → Core k) × Strip H × (H → Event.Other k) × (H → Column)
def drawAll : (H → Ticket) ≃ PackedAll k H where
  toFun a := ((fun j => (draw k (a j)).1), (fun i j => (draw k (a j)).2.1 i),
    (fun j => (draw k (a j)).2.2.2), (fun j => (draw k (a j)).2.2.1))
  invFun y j := (draw k).symm (y.1 j,fun i => y.2.1 i j,y.2.2.2 j,y.2.2.1 j)
  left_inv a := by funext j;simp
  right_inv y := by simp

variable [Fintype H] [DecidableEq H]
theorem decompose (f : (H → Ticket) → ℚ) :
    avg f = avg (fun a => avg (fun y => avg (fun d => avg (fun c =>
      f ((drawAll k H).symm (a,y,d,c)))))) := by
  rw [avgCongr (drawAll k H) f]
  simp_rw [avgProd]
#print axioms decompose
end
end Short2755.Primary.RootGame.Alias29.Reentry
