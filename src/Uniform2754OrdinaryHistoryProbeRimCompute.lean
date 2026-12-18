import Uniform2754OrdinaryHistoryProbeRimLocalFee
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

namespace Rim
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
variable {a w : Path} {x y : Site} {n t i j : ℕ}

local instance rcFinalProbe : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {S R : Finset Probe} {U : Span} {X : Leaves}

variable {u : StampKey w}

variable {J : Type} [Fintype J] (v : J → ℚ) (ranks : Ranks J)
    {P Q : Finset Probe}

theorem tagDate {B : Finset Probe} (guard : ∀ q ∈ B,∀ s,future s q)
    (L : List Label) (t : ℕ) : ∀ q ∈ tags B t L,future t q := by
  induction L generalizing t with
  | nil => exact fun q h => guard q h t
  | cons p L ih =>
    intro q h
    rw [tags,mem_union] at h
    rcases h with h|h
    · rw [badge] at h
      split at h
      · rw [mem_singleton] at h
        subst q
        exact Nat.le_refl _
      exact False.elim (notMem_empty _ h)
    have g := ih (t+1) q h
    cases q <;> simp only [future] at g ⊢ <;> first | exact g | omega

def localBill (w : Path) (t : ℕ) (U : Span) (Q : Finset Probe) (u : StampKey w) :=
  if flagged U (w.site t) (stamp u-t) (pt u) then 1 else localFee v ranks u Q

def compute (w : Path) (B : Finset Probe) (V : Span) : ℕ → List Label → ℚ
  | t,[] => ∑ u ∈ activeAt w t,localBill v ranks w t V B u
  | t,p::L =>
    (∑ u ∈ primaryAt w t,localBill v ranks w t (unpack p) (tags B t (p::L)) u) +
      compute w B V (t+1) L

theorem computeEq (w : Path) {B : Finset Probe} (guard : ∀ q ∈ B,∀ s,future s q)
    (V : Span) (L : List Label) (time : t+L.length=44) :
    readOut v ranks w B V t L = compute v ranks w B V t L := by
  induction L generalizing t with
  | nil =>
    simp only [List.length_nil,Nat.add_zero] at time
    subst t
    rw [readOut,compute]
    apply sum_congr rfl
    intro u hu
    rw [billed,localBill,feeEq v ranks (Or.inr ⟨rfl,hu⟩) (fun q h => guard q h 44)]
  | cons p L ih =>
    rw [readOut,compute,ih (t:=t+1) (by simp only [List.length_cons] at time;omega)]
    apply congrArg (fun z : ℚ => z + _)
    apply sum_congr rfl
    intro u hu
    rw [billed,localBill,feeEq v ranks (Or.inl hu) (tagDate guard (p::L) t)]

theorem compiledLength (w : Path) (X : ℕ → Leaves) (t n : ℕ) (U : Span) :
    (compile w X t n U).program.length=n := by
  induction n generalizing t U with
  | zero => rfl
  | succ n ih => simp only [compile,List.length_cons,ih]
#print axioms computeEq
end Rim
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
