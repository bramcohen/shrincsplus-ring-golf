import Uniform2754ChainWarmProofDot
import Uniform2754ChainWarmProofTraceLast
import Uniform2754ChainWarmProofPrune
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
open Polynomial _root_.Uniform2754.ChainRimPack

open _root_.Short2755.Primary.RootGame.Alias29.Geometry

open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.PackedRow.MenuDP
open PhysicalSum.ChainRim (guide)
open PhysicalSum.ChainRim.Temperature (jointValid Current)

set_option maxHeartbeats 2000000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536
open Wide.History2754.Draws


namespace Forward.RoundedRates.Send.Ticket
open PhysicalSum.ChainRim.Temperature (menuCost together)
open PhysicalSum.ChainRim (maskedCost)
abbrev norm := PhysicalSum.ChainRim.PackedRow.MenuDP.factor

def term (q : ℕ) (d : Fin 4) (count lim : ℕ) (m w : Mask) (b : Region) (s p y r : ℕ) :=
  (sparseCell q p y s r b (frontRow q d count m b.high)
    (backRow q (lateClass w lim) w b.high s) : ℚ) / (norm q 0 * norm q s)

theorem term_eq (q : ℕ) (d : Fin 4) (count lim : ℕ) (m w : Mask) (b : Region)
    (s p y r : ℕ) (hs : p+s ≤ q) (hy : y ≤ q) :
    ((sharedRaw.expand.P q d count m b r) *
      (sharedRaw.expand.T q d lim w b s r)).coeff ((q+1)*p+y) =
      term q d count lim m w b s p y r := by
  rw [terminalCell]
  simp only [sharedRaw,integerCellEq,term,norm,sparseEq hs hy]

def cost (q : ℕ) (d : Fin 4) (count lim : ℕ) (m w : Mask) (s p y : ℕ) :=
  ∑ b ∈ ([.short,.early,.late] : List Region).toFinset,
    ∑ r ∈ range (q+1), term q d count lim m w b s p y r

def subtotal (e : Ticket) (q : ℕ) (d : Fin 4) (m w : Mask) (j : ℕ) :=
  let c := e.cell q d j
  ∑ s ∈ range (c.ctx.extra+1), ∑ p ∈ range (c.ctx.common+1), ∑ y ∈ range (q+1),
    cost q d e.count c.limit m w s p y * PhysicalSum.ChainRim.Temperature.cost c.ctx s p y

private theorem exchange (A : Finset Region) (B C D : Finset ℕ)
    (f : Region → ℕ → ℕ → ℕ → ℚ) :
    ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, ∑ d ∈ D, f a b c d =
    ∑ c ∈ C, ∑ d ∈ D, ∑ a ∈ A, ∑ b ∈ B, f a b c d := by
  calc
    _ = ∑ x ∈ A ×ˢ B, ∑ y ∈ C ×ˢ D, f x.1 x.2 y.1 y.2 := by simp only [sum_product]
    _ = ∑ y ∈ C ×ˢ D, ∑ x ∈ A ×ˢ B, f x.1 x.2 y.1 y.2 := sum_comm
    _ = _ := by simp only [sum_product]

theorem exactTotal (e : Ticket) (q : ℕ) (d : Fin 4) (m w : Mask) (j : ℕ)
    (he : e.count ≤ q) :
    e.price sharedRaw.expand q d m w j = max 0 (e.subtotal q d m w j) := by
  unfold price menuCost PhysicalSum.ChainRim.Temperature.together PhysicalSum.ChainRim.maskedCost subtotal
  congr 1
  rw [sum_comm]
  apply sum_congr rfl
  intro s hs
  rw [exchange]
  apply sum_congr rfl
  intro p hp
  apply sum_congr rfl
  intro y hy
  have hy' := Nat.lt_succ_iff.mp (mem_range.mp hy)
  have h : p+s ≤ q := by
    simp only [mem_range,cell] at hs hp
    omega
  simp only [cost,sum_mul,term_eq _ _ _ _ _ _ _ _ _ _ _ h hy']

theorem small (q : ℕ) (d : Fin 4) (count lim : ℕ) (m w : Mask)
    (s p y : ℕ) (hq : q ≤ 12) (hs : p+s ≤ q) (hy : y ≤ q) :
    cost q d count lim m w s p y =
      ∑ r ∈ range (q+1),term q d count lim m w .short s p y r := by
  unfold cost
  rw [sum_eq_single_of_mem Region.short (by simp)]
  intro b _ hb
  apply sum_eq_zero
  intro r _
  rw [←term_eq _ _ _ _ _ _ _ _ _ _ _ hs hy]
  exact smallCell sharedRaw hq d count lim m w b s r _ hb

#print axioms exactTotal
#print axioms small

open _root_.Uniform2754.Small.Packed (limb polynomial_limb)
/-- Include all overlap counts and all three regions before extracting a digit. -/
def totalPoly (q : ℕ) (d : Fin 4) (count lim : ℕ) (m w : Mask) (s : ℕ) : ℕ[X] :=
  ∑ b ∈ ([.short,.early,.late] : List Region).toFinset,
    ∑ r ∈ range (q+1),
      Dot.packet q (leftWeight b r) (fun u k => (q+1)*u+(k-r)) (frontRow q d count m b.high) *
        Dot.packet q (rightWeight b s r) (fun e k => (q+1)*(e-s-r)+k)
          (backRow q (lateClass w lim) w b.high s)

def totalWord (q : ℕ) (d : Fin 4) (count lim : ℕ) (m w : Mask) (s B : ℕ) : ℕ :=
  ∑ b ∈ ([.short,.early,.late] : List Region).toFinset,
    Tight.loop (fun r =>
      Dot.pack q (leftWeight b r) (fun u k => (q+1)*u+(k-r)) (frontRow q d count m b.high) B *
        Dot.pack q (rightWeight b s r) (fun e k => (q+1)*(e-s-r)+k)
          (backRow q (lateClass w lim) w b.high s) B) (q+1)

theorem wordEq (q : ℕ) (d : Fin 4) (count lim : ℕ) (m w : Mask) (s B : ℕ) :
    (totalPoly q d count lim m w s).eval B = totalWord q d count lim m w s B := by
  simp only [totalPoly,totalWord,eval_finsetSum,eval_mul,Dot.packEq,Tight.loopEq]

theorem parse (q : ℕ) (d : Fin 4) (count lim : ℕ) (m w : Mask) (s p y B : ℕ)
    (hs : p+s ≤ q) (hy : y ≤ q) (fit : totalWord q d count lim m w s 1 < B) :
    cost q d count lim m w s p y =
      (limb B (totalWord q d count lim m w s B) ((q+1)*p+y) : ℚ) / (norm q 0 * norm q s) := by
  rw [←wordEq] at fit ⊢
  rw [polynomial_limb _ _ fit]
  simp only [totalPoly,finsetSum_coeff,Dot.packetEq,sparseEq hs hy,Nat.cast_sum,
    Finset.sum_div,cost,term]

#print axioms parse
