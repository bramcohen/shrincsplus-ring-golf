import Uniform2754OrdinaryHistoryProbePickUnitInvoice
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000
section
section
namespace Seam.Assignment

theorem homogeneous {X : Type} (K : (X → ℚ) → ℚ)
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

#print axioms homogeneous
end Seam.Assignment
end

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

section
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

open Signed

abbrev active (g : H → Status) (r : H → Choice) (b : H → Run) (j : H) :=
  (Wide.plainAfter (afterwards 7 g defer r) 8 b (fun _ => true) j).live=true

abbrev darkLabels (g : H → Status) (r : H → Choice) (b : H → Run) :=
  {j : H // ¬ active g r b j}

abbrev bookings (g : H → Status) (r : H → Choice) (b : H → Run) :=
  Equiv.Perm (Fin (Fintype.card (darkLabels g r b)))

variable {D : Type} [Fintype D] [DecidableEq D] (root : (D ↪ H) → Option H)
    (score : (D ↪ H) → H → ℕ) (early late : Chart)

def numericFee (u : ℕ) (g : H → Status) (y : Named D early.D late.D r b)
    (order : bookings g r b) :=
  let label (i : Fin (Fintype.card (darkLabels g r b))) :=
    ((Fintype.equivFin (darkLabels g r b)).symm (order i)).val
  mix (netList true (fun i => unitFee d root score early late y u g (label i)))
    (rateTable (Fintype.card {j : H // active g r b j})) 0

def numericBound (u : ℕ) (g : H → Status) (r : H → Choice) (b : H → Run) (v : ℚ) :=
  ∃ sort : Named D early.D late.D r b → bookings g r b,
    ∑ y,numericFee d root score early late u g y (sort y) ≤ v

theorem numericAccepted (funded : a.Funded) {v : ℚ}
    (bd : numericBound d root score early late a.u a.g r b v) :
    a.Accepted d q0 root score early late ((∏ j,a.N j) * v) := by
  obtain ⟨sort,limit⟩ := bd
  exact a.netAccepted d q0 root score early late funded sort limit

#print axioms numericAccepted
end BatchData
end Seam.Pool
end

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

structure NumericMenus (u : ℕ) (g : H → Status) (r : H → Choice) (b : H → Run)
    (near far : Board H) : Prop where
  plain : ∀ x (t : Scored H) A B,EligibleCharts (b:=b) d m x A B →
    numericBound (D:=t.D) d (fun _ => none)
      (fun v => t.apply v (fun _ => 0)) A B u g r b (near x t A B)
  shifted : ∀ x (t : Scored H) A B,EligibleCharts (b:=b) d m x A B →
    numericBound (D:=Unit ⊕ t.D) d (fun v => some ((separate v).1 ()))
      (fun v => t.apply (separate v).2 (fun _ => 0)) A B u g r b (far x t A B)

theorem normalizedBoards (funded : a.Funded) {near far : Board H}
    (cert : NumericMenus d m a.u a.g r b near far) {price : ℚ}
    (total : figure (r:=r) (b:=b) d Q z m s near far ≤ price) :
    ∃ l h : Board H,a.PricedMenus d q0 m l h ∧
      figure (r:=r) (b:=b) d Q z m s l h ≤ (∏ j,a.N j)*price := by
  let c := ∏ j,a.N j
  have pos : 0 ≤ c := prod_nonneg fun j _ => (a.endPositive j).le
  refine ⟨scaleBoard c near,scaleBoard c far,⟨?_,?_⟩,?_⟩
  · intro x t A B h
    exact a.numericAccepted d q0 _ _ A B funded (cert.plain x t A B h)
  · intro x t A B h
    exact a.numericAccepted d q0 _ _ A B funded (cert.shifted x t A B h)
  rw [figureScale _ _ _ _ _ _ _ pos]
  exact mul_le_mul_of_nonneg_left total pos

#print axioms normalizedBoards
end BatchData
end Seam.Pool
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
