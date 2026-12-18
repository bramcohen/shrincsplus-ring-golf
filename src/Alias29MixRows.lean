import Alias29GridPiece
import Alias29MarksSum
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Paths _root_.Alias29
open scoped Classical
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 17000
def piece (b s q r k a c : ℕ) (z : Count) (tag : ℕ → ℕ → Bool) (F : Next) (i : ℕ) :=
  let t := k+a+c
  let y := z.next q t i 0
  let h := if tag t i then 1 else 0
  let d := if tag t i then (2:ℚ) else 1
  (∑ j : Fin 12, ((bins b s 0 k a c i j:ℚ) * F y (laneIndex z.k r 0 t i j.val) +
    (gain b s k a c i j:ℚ) * F (z.next q t i h) (laneIndex z.k r 1 t i j.val) / d)) +
    (Integer.excess (Integer.shape b) s k a c i:ℚ) * F y 0
theorem mixPiece (b s q r k a c : ℕ) (z : Count) (tag : ℕ → ℕ → Bool) (F : Next)
    (hs : Integer.legalSlot (Integer.shape b) s) (hb : Integer.blocked s a c=false)
    (hk : k≠0) (ht : k+a+c≤6) :
    mixCost b s q r k a c z tag F =
      (∑ i ∈ range (k+a+c+1), piece b s q r k a c z tag F i) / ((radix b:ℚ)*2048) := by
  have h : s ≤ 4 := by unfold Integer.legalSlot at hs;omega
  unfold mixCost
  dsimp only
  rw [tableRows _ _ _ _ _ _ h (Or.inl rfl),tableRows _ _ _ _ _ _ h (Or.inr rfl),
      tableRows _ _ _ _ _ _ h (Or.inl rfl),marksSum _ _ _ _ _ _ _ _ h ht,
      ←sum_sub_distrib,sum_div,←sum_add_distrib,←sum_add_distrib,sum_div]
  apply sum_congr rfl
  intro i hi
  unfold piece
  dsimp only
  rw [add_div]
  congr 1
  rw [←sum_sub_distrib,sum_div,←sum_add_distrib,sum_div]
  apply sum_congr rfl
  intro j _
  have hle := (binsOrder b s k a c i j hs hb hk ht (by have := mem_range.mp hi;omega)).1
  rw [gain,Nat.cast_sub hle]
  simp only [hitUnit,laneUnit,if_true,one_ne_zero,if_false,ite_self,
    show ∀ x, (z.next q (k+a+c) i x).k = i from fun _ => rfl]
  ring
theorem mixBill (b s q r k a c : ℕ) (z : Count) (tag : ℕ → ℕ → Bool) (F : Next)
    (hs : Integer.legalSlot (Integer.shape b) s) (hb : Integer.blocked s a c=false)
    (hk : k≠0) (ht : k+a+c≤6) :
    blockFee b s q r k a c z tag F / (16*(radix b:ℚ))^(k+a+c) =
      (∑ i ∈ range (k+a+c+1), piece b s q r k a c z tag F i) / divCost b k a c := by
  have hn : ¬k+a+c≥7 := by omega
  simp only [blockFee,hn,hk,if_false,mixPiece _ _ _ _ _ _ _ _ _ _ hs hb hk ht,
    divCost,Integer.divisor,show FastRows.radix (Integer.shape b) = radix b from (canonData b).1,
    Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  ring
#print axioms mixBill
end
end Short2755.Primary.RootGame.Alias29.Reentry
