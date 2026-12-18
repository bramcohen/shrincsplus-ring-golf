import Uniform2754ChainWarmProofTraceRerate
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

open PhysicalSum.ChainRim.Temperature (Current)

namespace Forward
namespace RoundedRates
open Machine (State)


def terminal (q : ℕ) (d : Fin 4) :=
  eval 16 26 q d (lanes shelf (2^500) 16) (finalLane HistU16B8N1.catalogue (2^500))
    sharedRaw.expand (fun _ _ => false) 0

theorem terminalEq (u q : ℕ) (d : Fin 4) (K : PolicyRow) :
    eval u 26 q d (lanes shelf (2^500) u) (finalLane HistU16B8N1.catalogue (2^500))
      sharedRaw.expand K 0 = terminal q d := by
  funext r
  cases r with
  | inl x =>
    simp only [terminal,eval,fine,Adjusted.pooled,Adjusted.close]
    rfl
  | inr x =>
    simp only [terminal,eval,loose,roughCost]
    rfl

abbrev Trio := Fin 3 → Machine.State

def unionFine (S : Trio) := (univ : Finset (Fin 3)).biUnion fun a => (S a).retained

def weight (i : Fin 28) (a : Fin 3) := Load.commonPrice a i * Load.unitCap a * 10^6

def massFine (S : Trio) (i : Fin 28) (scale : ℕ) (s : Marked) :=
  ∑ a, if s ∈ (S a).retained then weight i a * ((S a).fineWeight s:ℚ)/scale else 0

def massWild (S : Trio) (i : Fin 28) (scale l : ℕ) :=
  ∑ a, weight i a * ((S a).fallbackWeight l:ℚ)/scale

def via (S : Trio) (i : Fin 28) (scale : ℕ) (T : Fin 4 → Row → ℚ) :=
  ∑ d : Fin 4,
    ((∑ s ∈ unionFine S, massFine S i scale s * T d (.inl s)) +
    ∑ l ∈ range (i.val+2),massWild S i scale l * T d (.inr l))

theorem mergeOne (S : Trio) (i : Fin 28) (scale : ℕ) (T : Row → ℚ) :
    (∑ a, weight i a * (S a).read (i.val+1) scale scale T) =
    (∑ s ∈ unionFine S, massFine S i scale s * T (.inl s)) +
    ∑ l ∈ range (i.val+2),massWild S i scale l * T (.inr l) := by
  simp only [Machine.State.read,Pi.add_apply,rowMass,wild,massFine,massWild,mul_add,
    sum_add_distrib,sum_mul]
  congr 1
  · rw [sum_comm (s:=unionFine S)]
    apply sum_congr rfl
    intro a _
    rw [mul_sum]
    have sub : (S a).retained ⊆ unionFine S :=
      fun _ h => mem_biUnion.mpr ⟨a,mem_univ _,h⟩
    symm
    refine (sum_subset sub ?_).symm.trans ?_
    · intro s _ h
      simp only [if_neg h,zero_mul]
    apply sum_congr rfl
    intro s hs
    rw [if_pos hs]
    ring
  rw [sum_comm (s:=range (i.val+2))]
  apply sum_congr rfl
  intro a _
  rw [mul_sum]
  apply sum_congr rfl
  intro l _
  ring

theorem mergeAll (S : Trio) (i : Fin 28) (scale : ℕ) (T : Fin 4 → Row → ℚ) :
    totalPrice i (fun a d => (S a).read (i.val+1) scale scale (T d)) = via S i scale T := by
  simp only [totalPrice,via,←mergeOne,sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  apply sum_congr rfl
  intro a _
  unfold weight
  ring

def terminalStates (V : Prices) (i : Fin 28) (scale : ℕ) (K : Fin 3 → PolicyRow) : Trio :=
  fun a => run V (2^500) (Event.width a) (i.val+1) 26 scale (K a) 7

theorem joined {V : Prices} (safe : Safe V (2^500)) (i : Fin 28) (K : Fin 3 → PolicyRow)
    {scale : ℕ} (hi : 0 < scale) (h : 3 ≤ i.val+1) :
    localCharge (2^500) i (Machine.guarded i (fun a _ => K a)) ≤
      via (terminalStates V i scale K) i scale (terminal (i.val+1)) := by
  rw [←mergeAll]
  refine (reduced V safe i (fun a _ => K a) (by positivity) hi h).trans ?_
  apply le_of_eq
  apply congrArg (totalPrice i)
  funext a d
  unfold endPrice tableAt
  simp only [terminalEq]
  rfl

#print axioms joined


def account (S : Trio) (i : Fin 28) (scale : ℕ) (T : Row → ℚ) :=
  (∑ s ∈ unionFine S, massFine S i scale s * T (.inl s)) +
    ∑ l ∈ range (i.val+2),massWild S i scale l * T (.inr l)

theorem viaEq (S : Trio) (i : Fin 28) (scale : ℕ) (T : Fin 4 → Row → ℚ) :
    via S i scale T = account S i scale (fun r => ∑ d,T d r) := by
  simp only [via,account,sum_add_distrib,mul_sum]
  rw [sum_comm (s:=unionFine S),sum_comm (s:=range (i.val+2))]

theorem weightNN (i : Fin 28) (a : Fin 3) : 0 ≤ weight i a := by
  unfold weight
  have a0 := Load.capPos a
  have b0 : 0 ≤ Load.commonPrice a i := by unfold Load.commonPrice Load.common; positivity
  positivity

theorem mergeCap {S : Trio} {i : Fin 28} {scale : ℕ} {T : Fin 4 → Row → ℚ}
    (fineBound : Marked → ℚ) (fallbackBound : ℕ → ℚ)
    (f : ∀ s ∈ unionFine S, (∑ d,T d (.inl s)) ≤ fineBound s)
    (g : ∀ l ≤ i.val+1, (∑ d,T d (.inr l)) ≤ fallbackBound l) :
    via S i scale T ≤ account S i scale (Sum.elim fineBound fallbackBound) := by
  rw [viaEq]
  apply add_le_add
  · apply sum_le_sum
    intro s hs
    apply mul_le_mul_of_nonneg_left (f s hs)
    apply sum_nonneg
    intro a _
    have := weightNN i a
    split <;> positivity
  apply sum_le_sum
  intro l hl
  apply mul_le_mul_of_nonneg_left (g l (Nat.lt_succ_iff.mp (mem_range.mp hl)))
  apply sum_nonneg
  intro a _
  have := weightNN i a
  positivity

#print axioms mergeCap
