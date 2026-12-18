import Uniform2754OrdinaryHistoryProbeLedger
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000


def needed (j : ℕ) : Probe → Prop
  | .early i _ => i<j
  | .later i ys => j ≤ i ∧ i<44 ∧ ys.length=45-i
  | .last _ => True
  | .cover _ => False

def selected (j : ℕ) (b : Bool) (q : Probe) :=
  needed j q ∨ (b=true ∧ q=.early j false)

def firstLoss (j : ℕ) (m : Claims) (b : Bool) :=
  ¬m (.early j b) ∧ ∀ q,selected j b q → m q

variable (j : ℕ) (m : Claims)
theorem whichLoss (hj : j<44) :
    enough j m ↔ ∃ b,firstLoss j m b := by
  constructor
  · rintro ⟨_,bad,past,future,last⟩
    have supply (q : Probe) (hq : needed j q) : m q := by
      cases q with
      | early i b => exact past i hq b
      | later i ys => exact future i hq.1 hq.2.1 ys hq.2.2
      | last i => exact last i
      | cover => exact False.elim hq
    by_cases h : m (.early j false)
    · refine ⟨true,fun e => bad (by intro b;cases b <;> assumption),?_⟩
      rintro q (hq|⟨_,rfl⟩)
      · exact supply q hq
      exact h
    exact ⟨false,h,fun q hq => supply q (hq.resolve_right (by simp))⟩
  rintro ⟨b,miss,pass⟩
  exact ⟨hj,fun e => miss (e b),fun i l u => pass (.early i u) (Or.inl l),
    fun i l h ys t => pass (.later i ys) (Or.inl ⟨l,h,t⟩),
    fun i => pass (.last i) (Or.inl trivial)⟩

theorem disjointLoss (a : firstLoss j m false) (b : firstLoss j m true) : False :=
  a.1 (b.2 _ (Or.inr ⟨rfl,rfl⟩))

theorem splitLoss (hj : j<44) :
    Masks.ind (enough j m) = ∑ b,Masks.ind (firstLoss j m b) := by
  rw [whichLoss _ _ hj,Fintype.sum_bool]
  by_cases h : firstLoss j m false
  · simp [Masks.ind,h,show ¬firstLoss j m true from disjointLoss _ _ h,show ∃ b,firstLoss j m b from ⟨_,h⟩]
  have t : (∃ b,firstLoss j m b) ↔ firstLoss j m true := by
    constructor
    · rintro ⟨b,e⟩
      cases b
      · exact False.elim (h e)
      exact e
    exact fun e => ⟨true,e⟩
  simp [Masks.ind,h,t]

#print axioms whichLoss
#print axioms splitLoss
variable (k : Fin 3) (j : ℕ) (r : Ticket)
def probeSweep (b : Bool) : ℕ → Finset Probe → ℚ
  | 0,U => Masks.ind (U=∅)
  | n+1,U => avg fun a : Ticket =>
      if probe k j r a (.early j b) then 0 else
        probeSweep b n (U.filter (fun q => ¬probe k j r a q))

def unpaid (x : Claims) (b : Bool) (U : Finset Probe) (n : ℕ) :=
  if x (.early j b) then (0 : ℚ) else
    probeSweep k j r b n (U.filter fun q => ¬x q)

theorem probeSweepNN (b : Bool) (n : ℕ) (U : Finset Probe) : 0 ≤ probeSweep k j r b n U := by
  induction n generalizing U with
  | zero => rw [probeSweep,Masks.ind];split <;> norm_num
  | succ n ih =>
    rw [probeSweep,avg]
    apply div_nonneg _ (by positivity)
    apply sum_nonneg
    intro a _
    split
    · exact le_rfl
    exact ih _

theorem unpaidNN (x : Claims) (b : Bool) (U : Finset Probe) (n : ℕ) :
    0 ≤ unpaid k j r x b U n := by
  unfold unpaid
  split
  · exact le_rfl
  exact probeSweepNN ..

theorem advance (x : Claims) (b : Bool) (U : Finset Probe) (n : ℕ) :
    unpaid k j r x b U (n+1) =
    avg (fun a => unpaid k j r (combineProbe x (probe k j r a)) b U n) := by
  by_cases e : x (.early j b)
  · simp only [unpaid,combineProbe,e,true_or,if_true]
    exact (avgConst _).symm
  rw [unpaid,if_neg e,probeSweep]
  apply congrArg avg
  funext a
  simp only [unpaid,combineProbe,e,false_or,not_or,filter_filter]

variable (U : Bool → Finset Probe)
def probeProjected (n : ℕ) (x : Claims) := ∑ b,unpaid k j r x b (U b) n

theorem solveProjection (hj : j<44) (need : ∀ b,∀ q ∈ U b,selected j b q)
    (n : ℕ) (x : Claims) :
    billFrom k j r x n ≤ probeProjected k j r U n x := by
  induction n generalizing x with
  | zero =>
    rw [billFrom,atZero,splitLoss _ _ hj]
    apply sum_le_sum
    intro b _
    by_cases e : firstLoss j x b
    · have z : ((U b).filter fun q => ¬x q) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro q h
        exact (mem_filter.mp h).2 (e.2 q (need b q (mem_filter.mp h).1))
      rw [unpaid,if_neg e.1,z,probeSweep,Masks.ind,if_pos e,Masks.ind,if_pos rfl]
    rw [Masks.ind,if_neg e]
    exact unpaidNN ..
  | succ n ih =>
    rw [billStep]
    apply (avgMono (fun a => ih (combineProbe x (probe k j r a)))).trans_eq
    unfold probeProjected
    rw [avgSeries]
    exact sum_congr rfl fun b _ => (advance _ _ _ _ _ _ _).symm

#print axioms solveProjection
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
