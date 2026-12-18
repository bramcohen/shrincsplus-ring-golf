import Uniform2754OrdinaryHistoryProbePickHomogeneous
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.Assignment

theorem homLarge {X : Type 1} (K : (X → ℚ) → ℚ)
    (linear : ∀ {Y : Type} (s : Finset Y) (g : Y → X → ℚ),
      K (fun d => ∑ i ∈ s,g i d) = ∑ i ∈ s,K (g i))
    {c : ℚ} (hc : 0 ≤ c) (g : X → ℚ) :
    K (fun d => c*g d) = c*K g := by
  have nat (n : ℕ) (f : X → ℚ) : K (fun d => (n:ℚ)*f d) = n*K f := by
    simpa only [sum_const,card_range,nsmul_eq_mul] using linear (range n) (fun _ => f)
  have den : 0 < (c.den:ℚ) := Nat.cast_pos.mpr c.den_pos
  have eq : (c.num:ℚ) = c*c.den := (div_eq_iff den.ne').mp (Rat.num_div_den c)
  have pos : 0 ≤ c.num := by
    have : (0:ℚ) ≤ c.num := eq.symm ▸ mul_nonneg hc den.le
    exact_mod_cast this
  have rep : (c.den:ℚ)*c = c.num.toNat := by
    rw [mul_comm,←eq,←Int.cast_natCast,Int.toNat_of_nonneg pos]
  apply mul_left_cancel₀ den.ne'
  rw [←nat,←mul_assoc,rep]
  simp only [←mul_assoc,rep,nat]

#print axioms homLarge
end Seam.Assignment
namespace Seam.Pool
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling

open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired
open Reentry.Partial.Flex.Wide.History2754
variable {H X : Type} [Fintype H] [DecidableEq H] [DecidableEq X] {q z : ℕ}
    {r : H → Choice} {b : H → Run} {w : Path} {m : Paired.Mask} {d : Fin 4}
    {Z : H → Finset X} {P : Finset (H → X)} {p : X → Path}

variable {u : ℕ} {key : X → Fin u} {S V L : H → Finset X}
    {g : H → Status} {M A N : H → ℚ}



open Assignment PhysicalSum
namespace BatchData
variable (a : BatchData p w r b) (d : Fin 4) (q0 : Vector11)

open Wide.History2754.Witness.Discount (Selection)
open Wide.History2754.Draws
variable (Q z : ℕ) (m : Paired.Mask) (s : Selection)
def scaleBoard (c : ℚ) (f : Board H) : Board H :=
  fun x t A B => c * f x t A B

theorem fareScale (x : Row H 8) (f : Chart → Chart → ℚ) {c : ℚ} (hc : 0 ≤ c) :
    menuFare (r:=r) (b:=b) d Q z m s x (fun A B => c*f A B) =
      c * menuFare (r:=r) (b:=b) d Q z m s x f := by
  have hi := fineOK Q z b x s.late s.fuel8
  have lo := beginOK Q z r m d s.early s.fuel7 [0,1,2,3] (by decide)
  unfold menuFare
  have h (a : Chart) := Assignment.homLarge (quoteFine Q z b x s.late s.fuel8)
    (fun i f => hi.linear i f) hc (f a)
  simp_rw [h]
  exact Assignment.homLarge (beginQuote Q z r m d s.early s.fuel7 [0,1,2,3])
    (fun i f => lo.linear i f) hc (fun a => quoteFine Q z b x s.late s.fuel8 (f a))

theorem figureScale (near far : Board H) {c : ℚ} (hc : 0 ≤ c) :
    figure (r:=r) (b:=b) d Q z m s (scaleBoard c near) (scaleBoard c far) =
      c * figure (r:=r) (b:=b) d Q z m s near far := by
  unfold figure
  rw [←avgTimes]
  apply congrArg Reentry.avg
  funext x
  unfold scaleBoard contest
  dsimp only
  simp_rw [fareScale (r:=r) (b:=b) d Q z m s x _ hc]
  rw [mul_add]
  have step (k : ℕ) (g : Scored H → ℚ) := Assignment.homLarge
    (scoreQuote s.first s.depth 254 k) (fun i f => linearQuote s.first s.depth 254 k i f) hc g
  exact congrArg₂ (·+·)
    (step _ (fun t => menuFare (r:=r) (b:=b) d Q z m s x (near x t)))
    (step _ (fun t => menuFare (r:=r) (b:=b) d Q z m s x (far x t)))

#print axioms figureScale
end BatchData
end Seam.Pool
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
