import Uniform2754ChainRepairGapPairsPortfolio
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Forest
open AnyCut.Grouped

theorem reuseTogether (l : List Spot) (k : ℕ) (B : Spot → ℚ) (f g : ℕ → ℚ) (r : ℚ) :
    SheetMass.reuse B (fun i => r*f i+g i) l k =
      r*SheetMass.reuse B f l k + SheetMass.reuse B g l k := by
  induction l generalizing k with
  | nil => rfl
  | cons u l ih => simp only [SheetMass.reuse,ih];ring

theorem rateTogether (a : AnyCut.Grouped.Shape) (w : Finset Spot) (k : ℕ) (f g : ℕ → ℚ) (r : ℚ) :
    pairRate a w k (fun h => r*f h+g h) =
      fun h => r*pairRate a w k f h+pairRate a w k g h := by
  funext h
  simp only [pairRate]
  split <;> ring

variable {j : ℕ} {i : Fin 63} {J : Type} (F : Roster n k j i J)
    (R : ℕ) (T : Finset Layout) (b : Layout → ℕ → Spot → ℚ) (V : Finset Spot → ℚ) (p : ℚ)

theorem portfolioTogether (f g : ℕ → ℚ) (r : ℚ) :
    portfolio F (fun h => r*f h+g h) R T b V p =
      r*portfolio F f R T b V p + portfolio F g R T b V p := by
  simp only [portfolio,priceRow,firstPrice,carried,matchedPrice,rateTogether,reuseTogether,
    add_mul,mul_assoc,sum_add_distrib,←mul_sum]
  ring

def pointFee (d h : ℕ) : ℚ := if h=d then 1 else 0

theorem portfolioVector (M : ℕ → ℚ) (z : ∀ h,n < h → M h=0) :
    portfolio F M R T b V p =
      ∑ d ∈ range (n+1),M d*portfolio F (pointFee d) R T b V p := by
  have t (S : Finset ℕ) : portfolio F (fun h => ∑ d ∈ S,M d*pointFee d h) R T b V p =
      ∑ d ∈ S,M d*portfolio F (pointFee d) R T b V p := by
    induction S using Finset.induction_on with
    | empty =>
      simp only [sum_empty]
      have e := portfolioTogether F R T b V p (fun _ => 0) (fun _ => 0) 1
      simp only [mul_zero,zero_add,one_mul] at e
      linarith
    | @insert d S h ih =>
      simp only [sum_insert h]
      rw [portfolioTogether, ih]
  rw [←t]
  have eq : (fun h => ∑ d ∈ range (n+1),M d*pointFee d h)=M := by
    funext h
    by_cases l : h≤n
    · simp [pointFee, mul_ite, l]
    simp [pointFee, mul_ite, l,z h (by omega)]
  rw [eq]
#print axioms portfolioVector
end Forest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
