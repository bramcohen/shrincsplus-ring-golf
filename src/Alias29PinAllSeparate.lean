import Alias29PinAllSigned
import Alias29PinAllBridge
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial
open Contacts Cover PhysicalRanks Finset Paired
open scoped Classical
noncomputable section
set_option maxHeartbeats 1250000
set_option maxRecDepth 8200
variable {H : Type} [Fintype H] [DecidableEq H] {w : Path} {g : H → Status} {R : Ranks H}
open Paths
def transpose8 (H : Type) : Ranks H ≃ Vector11 × (H → Vector11) where
  toFun r := (r.2,fun j i => r.1 i j)
  invFun x := (fun i j => x.2 j i,x.1)
  left_inv _ := rfl
  right_inv _ := rfl
def clean8 (r : Run) (x : Vector11) (B : Finset (Fin 8)) (y : Vector11) :=
  Masks.ind (∀ i ∈ B, let t := 36+i.val
                       let d := Paths.ordinary x t
                       ¬ d < (r.atSlot i.val).bid d (Paths.ordinary y t))
theorem splitAvg8 (f : H → Vector11 → ℚ) :
    avg (fun z : H → Vector11 => ∏ j,f j (z j)) = ∏ j,avg (f j) := by
  simp only [avg,prod_div_distrib,prod_const,card_univ,Fintype.card_fun,Nat.cast_pow]
  rw [Fintype.prod_sum f]
theorem priceAvg8 (r : H → Run) (B : Finset (Fin 8)) :
    avg (fun R => ∏ j,Masks.ind (noBid8 (r j) R j B)) =
      avg (fun x => ∏ j,avg (clean8 (r j) x B)) := by
  rw [avgCongr (transpose8 H),avgProd]
  apply congrArg avg
  funext x
  exact splitAvg8 (fun j => clean8 (r j) x B)
#print axioms priceAvg8
theorem sumAvg8 {A J : Type} [Fintype A] (s : Finset J) (f : A → J → ℚ) :
    avg (fun a => ∑ j ∈ s,f a j) = ∑ j ∈ s, avg (fun a => f a j) := by
  unfold avg
  rw [sum_comm,sum_div]
def factor8 (k : Bundle8 H) :=
  ∑ B : Finset (Fin 8),rate8 (spare k.1 k.2.1 k.2.2).card B *
    avg (fun x => ∏ j,avg (clean8 (k.2.1 j) x B))
theorem factorEq8 (k : Bundle8 H) :
    avg (fun R => (size8 R k:ℚ)) = factor8 k := by
  simp only [signed8]
  rw [avgSeries]
  unfold factor8
  apply sum_congr rfl
  intro B _
  rw [avgTimes,priceAvg8]
theorem quoteEq8 (g : H → Status) :
    endQuote g = ∑ k ∈ ledger8 g, factor8 k * tagPrice g k := by
  unfold endQuote quote8
  rw [sumAvg8]
  apply sum_congr rfl
  intro k _
  rw [avgRight,factorEq8]
#print axioms quoteEq8
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial
