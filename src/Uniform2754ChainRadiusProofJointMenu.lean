import Uniform2754ChainRimQuote
import Uniform2754ChainRadiusProofJointValue
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000

open Bands.Cohorts.Early
variable {n : ℕ} {g : Fin n → Status} {i : Fin 3} {m : Mask} {d : Fin 4}
    {choose : Guide} {r : Fin n → Choice}

open PackedRow
namespace Duty
open Wide.History2754.Draws
local notation "T" => afterwards 7 g defer r

namespace LatePair

namespace Joint

abbrev Rows := List Assignment.Block → ℚ

def fold (freq : Code → ℕ) (m t : ℕ) (W : ℕ → ℚ) (F : Rows) :=
  binSum (catalogue freq) (fun x =>
    if x.1 .count=m+t ∧ x.1 .age=t then W (x.1 .young) * F (residual freq x)
    else 0)

variable (freq : Code → ℕ) (m t : ℕ) (W : ℕ → ℚ)

theorem foldSum {U : Type} (I : Finset U) (F : U → Rows) :
    fold freq m t W (fun x => ∑ a ∈ I,F a x) =
      ∑ a ∈ I,fold freq m t W (F a) := by
  let V := fun (a : U) (x : Summary8) =>
    if x.1 .count=m+t ∧ x.1 .age=t then W (x.1 .young) * F a (residual freq x)
    else 0
  have h := binSumScale I (fun _ => 1) (catalogue freq) V
  simp only [one_mul] at h
  refine Eq.trans ?_ h
  apply congrArg (binSum (catalogue freq))
  funext x
  by_cases e : x.1 .count=m+t ∧ x.1 .age=t <;> simp [V,e,mul_sum]

theorem foldScale (a : ℚ) (F : Rows) :
    fold freq m t W (fun x => a * F x) = a * fold freq m t W F := by
  apply out
  intro x
  by_cases e : x.1 .count=m+t ∧ x.1 .age=t
  · simp only [if_pos e]
    ring
  simp [e]

theorem foldZero : fold freq m t W (fun _ => 0) = 0 := by
  simpa only [zero_mul] using foldScale freq m t W 0 (fun _ => 0)


open Polynomial

def slide (ctx : Context) (q : ℕ) (p : ℕ → ℚ[X]) (u : ℕ → ℕ → ℚ[X]) :=
  ∑ s ∈ range (ctx.extra+1),∑ r ∈ range (q+1),
    maskedCost q ctx.common (blended freq m t W s ctx.extra ctx.dark ctx.recent ctx.active)
      (p r*u s r)

theorem folded (ctx : Context) (q : ℕ) (p : ℕ → ℚ[X]) (u : ℕ → ℕ → ℚ[X]) :
    fold freq m t W (fun cs => together {ctx with blocks:=cs} q p u) =
      slide freq m t W ctx q p u := by
  simp only [together,slide,maskedCost]
  let V := fun s r a b cs => (p r*u s r).coeff ((q+1)*a+b) *
    kernelCost s ctx.extra ctx.dark ctx.recent ctx.active cs a b
  let A := range (ctx.common+1)
  let B := range (q+1)
  refine (foldSum freq m t W (range (ctx.extra+1))
    (fun s cs => ∑ r ∈ B,∑ a ∈ A,∑ b ∈ B,V s r a b cs)).trans ?_
  refine sum_congr rfl fun s _ => (foldSum freq m t W B
    (fun r cs => ∑ a ∈ A,∑ b ∈ B,V s r a b cs)).trans ?_
  refine sum_congr rfl fun r _ => (foldSum freq m t W A
    (fun a cs => ∑ b ∈ B,V s r a b cs)).trans ?_
  refine sum_congr rfl fun a _ => (foldSum freq m t W B (V s r a)).trans ?_
  exact sum_congr rfl fun b _ => foldScale freq m t W ((p r*u s r).coeff ((q+1)*a+b))
    (fun cs => kernelCost s ctx.extra ctx.dark ctx.recent ctx.active cs a b)

def plug (c : Cell) (cs : List Assignment.Block) : Cell :=
  { c with ctx:={ c.ctx with blocks:=cs } }

theorem lateSame (ctx : Context) (cs : List Assignment.Block) (b : Region) (q a r : ℕ) :
    latePart {ctx with blocks:=cs} b q a r = latePart ctx b q a r := by
  funext v
  cases v <;> rfl

theorem foldBill (c : Cell) (q : ℕ) (d : Fin 4) (l v : Mask) (s : Selection)
    (lim : c.ctx.common+c.ctx.extra ≤ q)
    (p : Region → ℕ → ℚ[X]) (u : Region → ℕ → ℕ → ℚ[X])
    (tp : ∀ b r, Tracks (PackedRow.earlyQuote q c.withheldCount c.debits d l s) (earlyPart c.ctx b q r) (p b r))
    (tt : ∀ b a r, Tracks (PackedRow.lateQuote q c.ctx.load c.limit v s) (latePart c.ctx b q a r) (u b a r)) :
    fold freq m t W (fun cs => (plug c cs).bill q d l v s) =
      ∑ b ∈ ([.short,.early,.late] : List Region).toFinset,
        slide freq m t W c.ctx q (p b) (u b) := by
  have h (cs : List Assignment.Block) := billMenus (plug c cs) q d l v s lim p u tp
    (fun b a r => by
      change Tracks _ (latePart {c.ctx with blocks:=cs} b q a r) _
      rw [lateSame]
      exact tt b a r)
  simp only [h]
  refine (foldSum freq m t W ([.short,.early,.late] : List Region).toFinset (fun b cs => together {c.ctx with blocks:=cs} q (p b) (u b))).trans ?_
  exact sum_congr rfl fun b _ => folded freq m t W c.ctx q (p b) (u b)

#print axioms foldBill
end Joint

end LatePair
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
