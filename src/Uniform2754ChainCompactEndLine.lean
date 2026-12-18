import Uniform2754ChainCompactEndSpill
namespace Uniform2754.ChainCompact.End
open Finset Uniform2754.Small Short2755.Primary.RootGame.Alias29.Reentry
open ChainBins.Group Paired.ChainHistory
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option exponentiation.threshold 100000

def interpolated (b : Mix.Prices) : CountTable := fun v i =>
  blend (endWidth b.cap (asState v)) (v .older)
    (endpointTable b false v i) (endpointTable b true v i)

theorem line_sum (m w n : ℕ) (f g : ℕ → ℚ) :
    ∑ i ∈ range n, blend m w (f i) (g i) =
    blend m w (∑ i ∈ range n, f i) (∑ i ∈ range n, g i) := by
  simpa using (blend_sum (m:=m) (w:=w) (range n) (fun _ => 1) f g)

theorem contract_line (m w n : ℕ) (M : ChainActive.Matrix)
    (f g : ℕ → ℕ → ℕ → ℚ) :
    ChainActive.contract n M (fun a c j => blend m w (f a c j) (g a c j)) =
    blend m w (ChainActive.contract n M f) (ChainActive.contract n M g) := by
  unfold ChainActive.contract
  simp_rw [blend_sum,line_sum]

theorem bill_line (p : Data) (v : Kind → ℕ) (t l i : ℕ) (M : ChainActive.Matrix)
    (hc : p.dest.cap=8) (hx : v .one=0) (hy : v .two=0) (hh : v .fresh=2) :
    ChainActive.bill 5 2 t l v (interpolated p.dest) i M =
    blend (6-(t+l)) (2-l)
      (ChainActive.bill 5 2 t l v (endpointTable p.dest false) i M)
      (ChainActive.bill 5 2 t l v (endpointTable p.dest true) i M) := by
  unfold ChainActive.bill
  rw [←blend_div,←contract_line]
  congr 1
  unfold ChainActive.contract
  apply sum_congr rfl
  intro a ha
  apply sum_congr rfl
  intro c hc'
  have ha' := mem_range.mp ha
  have hc'' := mem_range.mp hc'
  apply sum_congr rfl
  intro j _
  have width : endWidth p.dest.cap (asState (ChainBins.Group.advance v
      (ChainActive.destCounts (2+(t+l)) a c) t l)) = 6-(t+l) := by
    simp only [endWidth,used,asState,ChainBins.Group.advance,ChainActive.destCounts,hx,hy,hc]
    omega
  have older : ChainBins.Group.advance v (ChainActive.destCounts (2+(t+l)) a c) t l .older = 2-l := by
    simp [ChainBins.Group.advance,hh]
  simp only [interpolated,width,older]

theorem plain_price (p : Data) (v : Kind → ℕ) (t l i : ℕ)
    (hc : p.dest.cap=8) (hk : v .center=2) (hx : v .one=0) (hy : v .two=0) (hh : v .fresh=2)
    (hm : t+l ≤ 4) (hl : l ≠ 1) :
    ChainActive.bill 5 2 t l v (interpolated p.dest) i (matrix (2+(t+l)) (p.blob 0 (t+l))) =
      offers p i t l false := by
  rw [bill_line p v t l i _ hc hx hy hh, details p i l t hm,
      plain p i l t false hl, plain p i l t true hl,
      pilot_bill p v t l i 0 false hk hx hy hh, pilot_bill p v t l i 0 true hk hx hy hh]
  rfl

theorem w_price (p : Data) (v : Kind → ℕ) (i : ℕ)
    (hc : p.dest.cap=8) (hk : v .center=2) (hx : v .one=0) (hy : v .two=0) (hh : v .fresh=2) :
    ChainActive.bill 5 2 1 0 v (interpolated p.dest) i (matrix (2+(1+0)) (p.blob 1 (1+0))) =
      offers p i 1 0 true := by
  rw [bill_line p v 1 0 i _ hc hx hy hh,older,tagged,tagged,
      pilot_bill p v 1 0 i 1 false hk hx hy hh,pilot_bill p v 1 0 i 1 true hk hx hy hh]
  rfl

theorem h_price (p : Data) (v : Kind → ℕ) (t i : ℕ) (M : ChainActive.Matrix)
    (hc : p.dest.cap=8) (hx : v .one=0) (hy : v .two=0) (hh : v .fresh=2) (hm : t+1 ≤ 4)
    (endpoints : ∀ hi, ChainActive.bill 5 2 t 1 v (endpointTable p.dest hi) i M ≤
      endpointAsk p i 1 t hi) :
    ChainActive.bill 5 2 t 1 v (interpolated p.dest) i M ≤ offers p i t 1 false := by
  rw [bill_line p v t 1 i M hc hx hy hh,details p i 1 t hm]
  exact blend_mono (endpoints false) (endpoints true)

#print axioms plain_price
#print axioms w_price
#print axioms h_price
end Uniform2754.ChainCompact.End
