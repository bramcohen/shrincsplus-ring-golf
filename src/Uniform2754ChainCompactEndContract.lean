import Uniform2754ChainCompactEndGrid
namespace Uniform2754.ChainCompact.End
open Mix Finset
open Short2755.Primary.RootGame.Alias29.Reentry
open ChainBins.Group Paired.ChainHistory
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000
set_option exponentiation.threshold 100000

def endpointTable (b : Prices) (high : Bool) : CountTable :=
  fun v i => (atEnd b (asState v) high i : ℚ) / S

theorem contract_eq (b : Prices) (v : Kind → ℕ) (t l i blob : ℕ) (high : Bool) :
    ChainActive.contract (v .center+(t+l)) (matrix (v .center+(t+l)) blob)
      (fun a c j => endpointTable b high
        (ChainBins.Group.advance v (ChainActive.destCounts (v .center+(t+l)) a c) t l)
        (ChainActive.lane i (t+l) j)) =
    (Cell.total ((cells (v .center+(t+l)) blob).map
      (material b (asState v) t l high)) i : ℚ)/S := by
  rw [cell_total,enumerate _ _ _ (by intros; simp [fieldAt]),triangle_swap]
  unfold ChainActive.contract
  simp only [Nat.cast_sum,Nat.cast_mul,sum_div]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro c _
  apply sum_congr rfl
  intro j _
  simp only [endpointTable,matrix,row,vector,move,mul_div_assoc]

theorem bill_eq (b : Prices) (v : Kind → ℕ) (block t l i blob : ℕ) (high : Bool) :
    ChainActive.bill block (v .center) t l v (endpointTable b high) i
      (matrix (v .center+(t+l)) blob) =
    (Cell.total ((cells (v .center+(t+l)) blob).map
      (material b (asState v) t l high)) i : ℚ) / (S * ChainActive.denom block (v .center) (t+l) : ℕ) := by
  rw [ChainActive.bill,contract_eq,div_div,Nat.cast_mul]

theorem pilot_bill (p : Data) (v : Kind → ℕ) (t l i r : ℕ) (high : Bool)
    (hk : v .center = 2) (hx : v .one = 0) (hy : v .two = 0) (hh : v .fresh = 2) :
    ChainActive.bill 5 2 t l v (endpointTable p.dest high) i
      (matrix (2+(t+l)) (p.blob r (t+l))) =
    (ev i (entries p t l r high) : ℚ) / (S * ChainActive.denom 5 2 (t+l) : ℕ) := by
  have e := bill_eq p.dest v 5 t l i (p.blob r (t+l)) high
  rw [hk] at e
  have eq : material p.dest (asState v) t l high = material p.dest origin t l high := by
    funext o
    simp only [material,asState,origin,Mix.next,hk,hx,hy,hh]
  rw [eq] at e
  exact e

#print axioms pilot_bill
end Uniform2754.ChainCompact.End
