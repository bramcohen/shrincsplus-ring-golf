import Uniform2754ChainCompactEndLine
import Uniform2754ChainDetailedDiscount
import Uniform2754ChainCompactFullBill
import Uniform2754ChainActivePilot
namespace Uniform2754.ChainDetailed
open Finset Short2755.Primary.RootGame.Alias29
open Reentry ChainBins Paired.ChainHistory ChainCompact
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
variable {H : Type} [Fintype H] [DecidableEq H]

open Group

def matrixAt (blob : Full.Blob) (u b k m r : ℕ) :=
  End.matrix (k+m) (blob (Small.Packed.shape u b) k r m)

def loaded (blob : Full.Blob) (p : S) (q u b : ℕ) (s : Mix.State) (t l r : ℕ) :=
  ∀ a c, a+c ≤ s.k+(t+l) → ∀ j < 13,
    matrixAt blob u b s.k (t+l) r a c j ≠ 0 →
    ChainCompact.Page.support p q (b+1) (Mix.next s t l ⟨c,a,0⟩)

def span (q b : ℕ) (s : Mix.State) (t l : ℕ) :=
  if b<2 ∨ b=10 then 0 else ChainCompact.Page.cap q-s.k-s.x-s.y-(t+l)

def carrier (p : S) (q u b : ℕ) : CountTable := fun v i =>
  if ChainCompact.Page.support p q (b+1) (End.asState v) then
    ChainCompact.Page.price p q (b+1) (End.asState v) i
  else scalar q u (b+1) (End.asState v)

theorem carry (p : S) (q u b : ℕ) (v : Kind → ℕ) (i : ℕ) :
    nextTable p q u (b+1) v i ≤ carrier p q u b v i := by
  unfold nextTable live carrier
  split
  · exact min_le_left ..
  exact le_rfl

theorem mixed (p : S) (q b : ℕ) (v : Kind → ℕ) (i : ℕ) (hb : b < 11) :
    ChainCompact.Page.price p q (b+1) (End.asState v) i =
      Small.blend (if b=10 then 0 else ChainCompact.Page.span q (b+1) (End.asState v)) (v .older)
        (Full.endpoint p q b false v i) (Full.endpoint p q b true v i) := by
  by_cases h : b=10
  · subst b; rfl
  simp only [ChainCompact.Page.price,if_neg (show b+1 ≠ 11 by omega),Full.endpoint,
    Full.destination,if_neg h]
  rfl

theorem roleLine (blob : Full.Blob) (p : S) (q u b : ℕ) (v : Kind → ℕ)
    (t l i r : ℕ) (hb : b < 11) (ok : loaded blob p q u b (End.asState v) t l r) :
    let M := matrixAt blob u b (v .center) (t+l) r
    ChainActive.bill b (v .center) t l v (carrier p q u b) i M =
      Small.blend (span q b (End.asState v) t l) (v .fresh-l)
        (ChainActive.bill b (v .center) t l v (Full.endpoint p q b false) i M)
        (ChainActive.bill b (v .center) t l v (Full.endpoint p q b true) i M) := by
  dsimp only
  unfold ChainActive.bill
  rw [←End.blend_div,←End.contract_line]
  congr 1
  unfold ChainActive.contract
  apply sum_congr rfl
  intro a ha
  apply sum_congr rfl
  intro c hc
  apply sum_congr rfl
  intro j hj
  rw [mem_range] at ha hc hj
  by_cases z : matrixAt blob u b (v .center) (t+l) r a c j = 0
  · rw [z,Nat.cast_zero,zero_mul,zero_mul]
  have tag := ok a c (by simp only [End.asState];omega) j hj z
  rw [End.move] at tag
  let d := Group.advance v (ChainActive.destCounts (v .center+(t+l)) a c) t l
  have width : (if b=10 then 0 else ChainCompact.Page.span q (b+1) (End.asState d)) =
      span q b (End.asState v) t l := by
    simp only [d,ChainCompact.Page.span,End.endWidth,End.used,End.asState,Group.advance,
      ChainActive.destCounts,span]
    split_ifs <;> omega
  change ChainCompact.Page.support p q (b+1) (End.asState d) at tag
  dsimp only [d] at tag width
  simp only [carrier,if_pos tag,mixed p q b _ _ hb,width]
  try rfl

theorem promote (p : S) (q u b : ℕ) (s : H → Kind) (P : Finset H)
    (t l : ℕ) (sw : Bool) (d : Fin 4) (i : ℕ)
    (hk : ChainActive.centers s P = population s .center)
    (hm : P.card = population s .center + (t+l)) :
    activeRow u b s P t l sw d (nextTable p q u (b+1)) i ≤
    activeRow u b s P t l sw d (carrier p q u b) i := by
  simp only [ChainActive.activeBill _ _ _ _ _ _ _ _ _ _ _ hk hm,ChainActive.bill,
    ChainActive.contract]
  refine div_le_div_of_nonneg_right (sum_le_sum fun _ _ => sum_le_sum fun _ _ =>
    sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (carry ..) (by positivity)) (by positivity)
#print axioms promote
#print axioms roleLine
end
end Uniform2754.ChainDetailed
