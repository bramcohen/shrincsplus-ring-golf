import SignLogCapMomentCatalogueCompletion2752
import SignLogCapMomentHTFrameBudgetLayout2752

/-! Installed rank blocks in bottom-up upper model order.
See docs/reduction/SharedHTModelSlotLayout2752.md. -/

namespace Alias29.U2752.LogCap.Price
open Alias29.U2752.Signer.Scan.Attached (Layer)
open Alias29.U2752.LowerFrames (count)
open Alias29.U2752.LogHeap (capacity)
open Alias29.U2752.LogHeap.Logical.Upper (layerNumber)
open Alias29.U2752.LogHeap.Logical.Traverse (tipQueryCount)
open Uniform2752.GiveUp.LogRows.Orders
open UpperModel (model number)
open Uniform2752.Trees (Shape ht)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

structure ModelWordBlock where
  frame : ℕ
  scratch : Bool
  width : ℕ
  deriving DecidableEq

structure ModelWordRank where
  frame : ℕ
  scratch : Bool
  rank : ℕ
  deriving DecidableEq

private def tipWordBlocks (l : Layer) (j : ℕ) : List ModelWordBlock :=
  let final := ⟨j,false,capacity l j⟩
  if tipQueryCount l = 2 then [⟨j,true,capacity l j⟩,final] else [final]

private def subtreeWordBlocks (l : Layer) (j : ℕ) : Shape → List ModelWordBlock
  | .leaf _ => tipWordBlocks l j
  | .join _ _ _ a b =>
    subtreeWordBlocks l (2*j) a ++ subtreeWordBlocks l (2*j+1) b ++ [⟨j,false,capacity l j⟩]

/-- Left model, then right model. The root's offers use a separate tape. -/
def installedModelWordBlocks (l : Layer) : List ModelWordBlock :=
  match ht (layerNumber l) with
  | .leaf _ => []
  | .join _ _ _ a b => subtreeWordBlocks l 2 a ++ subtreeWordBlocks l 3 b

def ModelWordBlock.slots (rows : List ModelWordBlock) : ℕ :=
  (rows.map ModelWordBlock.width).sum

def installedFrameBlocks (l : Layer) : List ModelWordBlock :=
  (List.range' 2 (count l-2)).flatMap fun j =>
    if count l / 2 ≤ j then tipWordBlocks l j else [⟨j,false,capacity l j⟩]

private def blockLE (a b : ModelWordBlock) : Bool :=
  decide (a.frame < b.frame) ||
    (decide (a.frame = b.frame) && (a.scratch || !b.scratch))

theorem installed_model_blocks_perm (l : Layer) :
    (installedModelWordBlocks l).Perm (installedFrameBlocks l) := by
  have sorted : (installedModelWordBlocks l).mergeSort blockLE = installedFrameBlocks l := by
    cases l <;> decide +kernel
  rw [← sorted]
  exact (List.mergeSort_perm _ _).symm

theorem installed_model_block_slots (l : Layer) :
    ModelWordBlock.slots (installedModelWordBlocks l) =
      (model (layerNumber l) (number (layerNumber l))).T := by
  cases l <;> decide +kernel

/-- Decode a slot by subtracting the widths of preceding blocks. -/
def modelWordAt : List ModelWordBlock → ℕ → Option ModelWordRank
  | [], _ => none
  | r::rows, k =>
    if k < r.width then some ⟨r.frame,r.scratch,k⟩ else modelWordAt rows (k-r.width)

theorem modelWordAt_block (before after : List ModelWordBlock) (r : ModelWordBlock)
    (k : ℕ) (inside : k < r.width) :
    modelWordAt (before ++ r::after) (ModelWordBlock.slots before + k) =
      some ⟨r.frame,r.scratch,k⟩ := by
  induction before with
  | nil => simp [ModelWordBlock.slots,modelWordAt,inside]
  | cons b rest ih =>
    simp only [ModelWordBlock.slots,List.map_cons,List.sum_cons,List.cons_append] at ih ⊢
    rw [modelWordAt,if_neg (by omega),show b.width + (rest.map ModelWordBlock.width).sum + k -
      b.width = (rest.map ModelWordBlock.width).sum + k by omega]
    exact ih

theorem modelWordAt_contains (rows : List ModelWordBlock) (k : ℕ)
    (inside : k < ModelWordBlock.slots rows) :
    ∃ (r : ModelWordBlock) (a : ℕ), r ∈ rows ∧ a < r.width ∧
      modelWordAt rows k = some ⟨r.frame,r.scratch,a⟩ := by
  induction rows generalizing k with
  | nil =>
    simp [ModelWordBlock.slots] at inside
  | cons b rest ih =>
    by_cases front : k < b.width
    · exact ⟨b,k,List.mem_cons_self ..,front,by simp [modelWordAt,front]⟩
    · have bound : k-b.width < ModelWordBlock.slots rest := by
        simp only [ModelWordBlock.slots,List.map_cons,List.sum_cons] at inside ⊢
        omega
      obtain ⟨r,a,member,rank,decodes⟩ := ih _ bound
      exact ⟨r,a,List.mem_cons_of_mem _ member,rank,by simpa [modelWordAt,front] using decodes⟩

theorem installed_model_word_at (l : Layer)
    (ix : Fin (model (layerNumber l) (number (layerNumber l))).T) :
    ∃ (r : ModelWordBlock) (a : ℕ), r ∈ installedFrameBlocks l ∧ a < r.width ∧
      modelWordAt (installedModelWordBlocks l) ix.val = some ⟨r.frame,r.scratch,a⟩ := by
  have bound : ix.val < ModelWordBlock.slots (installedModelWordBlocks l) := by
    rw [installed_model_block_slots]
    exact ix.isLt
  obtain ⟨r,a,member,rank,decodes⟩ := modelWordAt_contains _ _ bound
  exact ⟨r,a,(installed_model_blocks_perm l).mem_iff.mp member,rank,decodes⟩

#print axioms installed_model_word_at
end
end Alias29.U2752.LogCap.Price
