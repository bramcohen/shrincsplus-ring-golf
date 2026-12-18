import Uniform2754ChainRimLift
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

set_option maxHeartbeats 220000

namespace Joint
open Signed

def valid (cs : List Assignment.Block) := ∀ c ∈ cs,0 ≤ c.u

theorem aggregatePositive (cs : List Assignment.Block) (h : valid cs) (F : Assignment.Eval)
    (ok : ∀ i j, 0 ≤ F i j) : 0 ≤ Assignment.aggregate cs F := by
  induction cs generalizing F with
  | nil => exact ok 0 0
  | cons c cs ih =>
    rw [Assignment.aggregate,category]
    refine sum_nonneg fun i _ => mul_nonneg (by positivity)
      (mul_nonneg (pow_nonneg (h _ (by simp)) _) ?_)
    exact ih (fun j hj => h _ (List.mem_cons_of_mem c hj)) _ (fun _ _ => ok ..)

theorem kernelPositive (s R n H c : ℕ) (cs : List Assignment.Block) (h : valid cs) (D j : ℕ) :
    0 ≤ kernelCost s R n H c cs D j := by
  unfold kernelCost
  refine mul_nonneg (by positivity) (aggregatePositive cs h _ ?_)
  intro i k
  split
  · exact sleepingNN ..
  exact le_rfl

theorem evaluatePositive (d e N R q H c : ℕ) (cs : List Assignment.Block) (h : valid cs)
    (A : ℕ → ℚ) (Y : ℕ → ℕ → ℚ) (ha : ∀ i,0 ≤ A i) (hy : ∀ s j,0 ≤ Y s j) :
    0 ≤ evaluate d e N R q H c cs A Y := by
  unfold evaluate
  refine sum_nonneg fun s _ => sum_nonneg fun r _ => ?_
  split
  · rename_i ok
    rw [rowCross _ _ _ _ _ _ _ _ _ _ _ (by unfold feasible at ok;omega)]
    exact sum_nonneg fun i _ => sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (mul_nonneg (ha i) (by positivity))
        (mul_nonneg (hy s j) (by positivity))) (kernelPositive _ _ _ _ _ cs h _ _)
  exact le_rfl

def pos (v : Cost) := 0 ≤ v.1 ∧ 0 ≤ v.2

theorem padPositive (k : ℕ) (f : Bool → ℚ) (h : 0 ≤ f true) : pos (padded k f) :=
  ⟨le_max_of_le_right (mul_nonneg (Nat.cast_nonneg k) h),h⟩

theorem coeffPositive (L : Vectors) (h : ∀ c ∈ L,pos c) (i : ℕ) :
    0 ≤ Assignment.coeff L i := by
  induction L generalizing i with
  | nil => rw [Assignment.coeff];split <;> norm_num
  | cons c cs ih =>
    have sub := ih (fun j hj => h _ (List.mem_cons_of_mem c hj))
    have p := h c (by simp)
    rw [Assignment.coeff]
    refine add_nonneg (mul_nonneg p.1 (sub _)) ?_
    split
    · exact le_rfl
    exact mul_nonneg p.2 (sub _)

theorem advancePositive (v : Cost) (h : pos v) (f : ℕ → ℚ) (ok : ∀ j,0 ≤ f j) (i : ℕ) :
    0 ≤ advance v f i := by
  unfold advance
  refine add_nonneg (mul_nonneg h.1 (ok _)) ?_
  split
  · exact le_rfl
  exact mul_nonneg h.2 (ok _)

theorem duplexPositive (L : PairList) (h : ∀ c ∈ L,pos c.1 ∧ pos c.2) (s i : ℕ) :
    0 ≤ duplex L s i := by
  induction L generalizing s i with
  | nil => rw [duplex];split <;> norm_num
  | cons c cs ih =>
    have sub := ih (fun j hj => h _ (List.mem_cons_of_mem c hj))
    have p := h c (by simp)
    rw [duplex]
    refine add_nonneg (advancePositive _ p.1 _ (sub _) _) ?_
    split
    · exact le_rfl
    exact advancePositive _ p.2 _ (sub _) _

theorem endPositive (w k : ℕ) (C : Finset Wide.Ticket) :
    pos (endPair w k C).1 ∧ pos (endPair w k C).2 := by
  constructor
  · exact padPositive k _ (sum_nonneg fun t _ => feeNN ..)
  apply padPositive
  exact div_nonneg (sum_nonneg fun t _ => mul_nonneg (by positivity) (feeNN ..)) (by norm_num)

theorem ratesPositive (ctx : Context) (d e : ℕ) (v : Cards) :
    ∀ c ∈ finalRates ctx d e v,pos c.1 ∧ pos c.2 := by
  cases v with
  | nil => simp [finalRates]
  | cons t ts =>
    intro c hc
    rw [finalRates,List.mem_cons] at hc
    rcases hc with rfl|h
    · exact endPositive ..
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp h
    exact endPositive ..

theorem inputPositive (d : Fin 4) (shift : Bool) (tags : List ℕ) (u : Cards) :
    ∀ f ∈ input d shift tags u,0 ≤ f true := by
  intro f hf
  have scores : ∀ f ∈ tags.map (firstMenu d shift),0 ≤ f true := by
    intro z hz
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hz
    exact PackedRow.firstPositive d shift k
  have early : ∀ f ∈ u.map (fun C => menu C earlyUnit),0 ≤ f true := by
    intro z hz
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hz
    exact sum_nonneg fun _ _ => feeNN ..
  unfold input at hf
  try dsimp only at hf
  split at hf
  · rw [List.mem_append,List.mem_cons] at hf
    rcases hf with (rfl|h)|h
    · exact feeNN ..
    · exact scores _ h
    exact early _ h
  exact (List.mem_append.mp hf).elim (scores _) (early _)

theorem finalPositive (ctx : Context) (h : valid ctx.blocks) (d : Fin 4) (shift : Bool)
    (tags : List ℕ) (u v : Cards) : 0 ≤ PackedRow.finalPrice ctx d shift tags u v := by
  unfold PackedRow.finalPrice listPrice
  dsimp only
  split
  · apply evaluatePositive _ _ _ _ _ _ _ _ h
    · apply coeffPositive
      intro c hc
      obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hc
      exact padPositive _ _ (inputPositive d shift tags u _ hf)
    exact duplexPositive _ (ratesPositive _ _ _ _)
  exact le_rfl

#print axioms finalPositive
end Joint

namespace Joint
open Signed

theorem scorePositive (rule : ℕ → ℕ → Move) (n h k : ℕ) (g : List ℕ → ℚ)
    (p : ∀ j,0 ≤ g j) : 0 ≤ scList rule n h k g := by
  induction n generalizing h k g with
  | zero => exact p []
  | succ n ih =>
    rw [scList]
    split
    · exact p []
    split
    · exact p []
    · exact sum_nonneg fun v _ => mul_nonneg (by positivity) (ih _ _ _ (fun j => p _))
    split
    · refine sum_nonneg fun j _ => div_nonneg ?_ (by positivity)
      split
      · exact p _
      exact ih _ _ _ (fun j => p _)
    exact p []

theorem slotPositive (J : ℕ) (C : Finset Wide.Ticket) (rule : ℕ → ℕ → Move)
    (n h k : ℕ) (g : Cards → ℚ) (p : ∀ j,0 ≤ g j) : 0 ≤ stList J C rule n h k g := by
  induction n generalizing h k g with
  | zero => exact p []
  | succ n ih =>
    rw [stList]
    split
    · exact p []
    split
    · exact p []
    · exact sum_nonneg fun v _ => mul_nonneg (by positivity) (ih _ _ _ (fun j => p _))
    split
    · refine sum_nonneg fun j _ => div_nonneg ?_ (by positivity)
      dsimp only
      split
      · exact p _
      exact ih _ _ _ (fun j => p _)
    exact p []

theorem stackPositive (J due : Fin 4 → ℕ) (rule : Fin 4 → ℕ → ℕ → Move)
    (n : ℕ) (L : List (Fin 4)) (g : Cards → ℚ) (p : ∀ j,0 ≤ g j) :
    0 ≤ stackList J due rule n L g := by
  induction L generalizing g with
  | nil => exact p []
  | cons e es ih =>
    rw [stackList]
    exact slotPositive _ _ _ _ _ _ _ fun a => ih _ fun b => p _

theorem finePositive (q z total limit : ℕ) (v : Fin 4 → Prop) (rule : Rules)
    (n : ℕ) (g : Cards → ℚ) (p : ∀ j,0 ≤ g j) :
    0 ≤ PackedRow.fine q z total limit v rule n g := by
  unfold PackedRow.fine
  cases Wide.History2754.firstLoss v [0,1,2,3] with
  | none => exact stackPositive _ _ _ _ _ _ p
  | some i =>
    dsimp only
    by_cases h : 2 ≤ i.val ∧ ∀ j,v j → j=i
    · rw [if_pos h]
      exact slotPositive _ _ _ _ _ _ _ p
    rw [if_neg h]
    exact stackPositive _ _ _ _ _ _ p

theorem onePositive (ctx : Context) (h : valid ctx.blocks) (q z limit : ℕ)
    (debits : Fin 4 → ℕ) (d : Fin 4) (m v : Mask) (s : Selection)
    (shift : Bool) (ns : List ℕ) :
    0 ≤ PackedRow.oneMask ctx q z limit debits d m v s shift ns :=
  stackPositive _ _ _ _ _ _ fun a => finePositive _ _ _ _ _ _ _ _ fun l =>
    finalPositive ctx h d shift ns a l

theorem billPositive (c : Cell) (h : valid c.ctx.blocks) (q : ℕ)
    (d : Fin 4) (l v : Mask) (s : Selection) : 0 ≤ c.bill q d l v s := by
  unfold Cell.bill PackedRow.run
  exact add_nonneg (scorePositive _ _ _ _ _ (onePositive _ h _ _ _ _ _ _ _ _ _))
    (scorePositive _ _ _ _ _ (onePositive _ h _ _ _ _ _ _ _ _ _))

#print axioms billPositive
end Joint

end LatePair
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
