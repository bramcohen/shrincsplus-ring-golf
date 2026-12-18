import Alias29PayMix
import Alias29ContactsModeSplit
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Paths Frame _root_.Alias29
open scoped Classical
noncomputable section
set_option maxHeartbeats 2650000
set_option maxRecDepth 16000
abbrev Next := Count → ℕ → ℚ
def laneIndex (k r h t i j : ℕ) :=
  if r=0 ∨ i=0 then 0 else Lanes.nextLane r j (t-k-h)
def laneUnit (b k r h t : ℕ) (F : Next) (z : Count) (j : Fin 12) :=
  F z (laneIndex k r h t z.k j) / (radix b * (2048:ℚ))
def markUnit (b : ℕ) (F : Next) (z : Count) :=
  if z.k=0 then 0 else F z 0 / (radix b:ℚ)
def regular (b k r : ℕ) (F : Next) : Mode.Pay := fun z h t =>
  gridPay b (fun _ => laneUnit b k r h t F z) z.k
def extra (b : ℕ) (F : Next) : Pay := fun z _ n flags =>
  ∑ d ∈ Icc 1 3, slotPay d (fun _ => markUnit b F z) z.k n flags
def hitUnit (b q r t : ℕ) (z : Count) (tag : ℕ → Bool) (F : Next) (h i : ℕ) (j : Fin 12) :=
  let state := z.next q t i (if tag i then h else 0)
  let price := laneUnit b z.k r h t F state j
  if h=0 then price else 2 * (price / (if tag i then (2:ℚ) else 1))
def plainUnit (b q t : ℕ) (z : Count) (F : Next) (i : ℕ) :=
  markUnit b F (z.next q t i 0)

variable {H : Type} [Fintype H] [DecidableEq H] {g : H → Stage} {b : ℕ} (o : Overlay b g)
  (f : Frame g) (tag : ℕ → ℕ → Bool) (F : Next) (r : ℕ)
theorem togetherEq :
    Mode.together o f tag (regular b o.count.k r F) (extra b F) =
      fun h => withMarks b (hitUnit b (Fintype.card H) r f.active.card o.count (tag f.active.card) F (if h=0 then 0 else 1))
        (plainUnit b (Fintype.card H) f.active.card o.count F) (if h=0 then 1 else 2) := by
  funext h i n flags
  by_cases hh : h=0
  · subst h
    simp [Mode.together,Mode.merged,Mode.fees,fees,regular,extra,withMarks,hitUnit,plainUnit,
      gridPay,slotPay,Count.next]
  · have hn : (1:ℕ) ≠ 0 := by decide
    simp only [Mode.together,Mode.merged,Mode.fees,fees,regular,extra,withMarks,hitUnit,plainUnit,
      gridPay,slotPay,Mode.rebate,hh,hn,if_false,Count.next]
    rw [sum_div,mul_sum]
    congr 1
    apply sum_congr rfl
    intro j _
    ring
end
end Short2755.Primary.RootGame.Alias29.Reentry
