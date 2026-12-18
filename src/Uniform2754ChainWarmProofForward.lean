import Uniform2754ChainWarmProofRows
import Uniform2754ChainRimWarmShared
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

/-- The two lanes retain a full marked state or aggregate by the live count. -/
abbrev Row := Marked ⊕ ℕ
abbrev PolicyRow := ℕ → Marked → Bool
abbrev SumAt (I : Type) := (I → ℚ) → ℚ

def chooseRow (K : PolicyRow) (p : ℕ) (s : Marked) : Row :=
  if K p s then .inl s else .inr s.base.lit

/-- Key shared after arrivals, before paying the two rank lanes. -/
structure Key where
  live : ℕ
  arrivals : ℕ
  late : ℕ
  one : ℕ
  two : ℕ
  markOne : ℕ
  markTwo : ℕ
  deriving DecidableEq

def compress (s : Marked) (n t h : ℕ) : Key :=
  ⟨s.base.lit,n,t,s.base.one,s.base.two-t,s.one,s.two-h⟩

def Key.next (x : Key) (j z : ℕ) : Marked :=
  ⟨⟨j,x.live+x.arrivals-j,x.one,x.two⟩,z,x.markOne,x.markTwo⟩

theorem successor (s : Marked) (n t h j z : ℕ) :
    (compress s n t h).next j z = s.step j n t h z := rfl

abbrev Slot := Key ⊕ ℕ
variable (u k q : ℕ) (d : Fin 4) (A : PairCharges) (D : EndCharges)
    (W : Library) (K : PolicyRow)

def arrive (p : ℕ) (f : SumAt Row) : SumAt Slot := fun g => f fun
  | .inl s => planned s (q-s.base.size) (current u (index p))
      fun n t h => if n<k then g (.inl (compress s n t h)) else 0
  | .inr l => g (.inr l)

def rank (p : ℕ) (f : SumAt Slot) : SumAt Row := fun g => f fun
  | .inl x => ∑ j ∈ range (x.live+x.arrivals+1),
      let w := A (index p) ∅ x.live x.arrivals x.late j
      w false * g (chooseRow K p (x.next j 0)) + w true * g (chooseRow K p (x.next j 1))
  | .inr l => fallback q k l (majorant A p l) (fun j => g (.inr j))

def push (p : ℕ) (f : SumAt Row) : SumAt Row :=
  rank k q A K p (arrive u k q p f)

def eval (p : ℕ) : Row → ℚ
  | .inl s => fine u k q d A D W K p s
  | .inr l => loose k q d A D W p l

theorem nonnegative (p l : ℕ) : 0 ≤ loose k q d A D W p l := by
  cases p <;> rw [loose] <;> exact le_max_left ..

theorem fallbackPositive (p l : ℕ) :
    0 ≤ fallback q k l (majorant A p l) (loose k q d A D W p) := by
  unfold fallback banded lift scan
  iterate 2
    apply sum_nonneg
    intro i _
    apply mul_nonneg (by unfold Cohorts.unit; positivity)
  dsimp only
  split
  · exact sum_nonneg fun j _ => mul_nonneg (peakNN ..) (nonnegative ..)
  exact le_rfl

theorem readChosen (p : ℕ) (s : Marked) :
    eval u k q d A D W K p (chooseRow K p s) =
    if K p s then fine u k q d A D W K p s else loose k q d A D W p s.base.lit := by
  unfold chooseRow
  split <;> rfl

theorem pushExact (p : ℕ) (f : SumAt Row) :
    f (eval u k q d A D W K (p+1)) =
    push u k q A K p f (eval u k q d A D W K p) := by
  unfold push rank arrive
  apply congrArg f
  funext x
  cases x with
  | inl s =>
    rw [show eval u k q d A D W K (p+1) (.inl s) = fine u k q d A D W K (p+1) s by rfl]
    simp only [fine,ChainRim.pairedStep,compress,Key.next,readChosen,Marked.step,Counts.advance]
    rfl
  | inr l =>
    simp only [eval,loose,max_eq_right (fallbackPositive ..)]

def traverse : ℕ → SumAt Row → SumAt Row
  | 0,f => f
  | p+1,f => traverse p (push u k q A K p f)

theorem traverseExact (p : ℕ) (f : SumAt Row) :
    f (eval u k q d A D W K p) = traverse u k q A K p f (eval u k q d A D W K 0) := by
  induction p generalizing f with
  | zero => rfl
  | succ p ih => exact (pushExact u k q d A D W K p f).trans (ih _)

def seed : SumAt Row := fun g =>
  rootMix u q (fun l => if l=0 then 0 else g (chooseRow K 7 ⟨⟨l,0,0,0⟩,0,0,0⟩))

theorem rootExact :
    rootMix u q (canonical u k q d A D W K).initial =
      traverse u k q A K 7 (seed u q K) (eval u k q d A D W K 0) := by
  rw [←traverseExact]
  unfold seed
  apply congrArg (rootMix u q)
  funext l
  simp only [RowPlan.initial,RowPlan.read,canonical,readChosen]
  rfl

#print axioms rootExact

/-- Exact forward evaluation for the same local policy, without any state-count assumption. -/
def invoice (unit : ℕ) (i : Fin 28) (K : Local) :=
  (∑ a : Fin 3,Load.commonPrice a i *
    (∑ j : Fin 4, Load.unitCap a *
      (let u := Event.width a
       let A := lanes shelf unit u
       let D := finalLane HistU16B8N1.catalogue unit
       let n := i.val+1
       traverse u 26 n A (K a j) 7 (seed u n (K a j))
         (eval u 26 n j A D sharedRaw.expand (K a j) 0)))) * 10^6

theorem invoiceExact (unit : ℕ) (i : Fin 28) (hi : 3 ≤ i.val+1) (K : Local) :
    localCharge unit i K = invoice unit i K := by
  unfold localCharge charge invoice
  simp only [planRate,if_neg (show ¬ i.val+1 ≤ 2 by omega),scheduled,rootExact]

#print axioms invoiceExact
