import SignLogCapMomentCatalogueRecordBudget2752

/-! The priced HT shape and the installed frame query bill.
See docs/reduction/SharedHTFrameBudgetLayout2752.md. -/

namespace Alias29.U2752.LogCap.Price
open ShrincsGolf
open Alias29.U2752.Signer.Scan.Attached (Layer)
open Alias29.U2752.LowerFrames (count)
open Alias29.U2752.LogHeap (modulus)
open Alias29.U2752.LogHeap.Logical (Inputs H₀)
open Alias29.U2752.LogHeap.Logical.Traverse
  (NativeOffer NativeOfferTape NativeOfferStatuses CatalogueClock frameQueryWeight tipQueryCount)
open Alias29.U2752.LogHeap.Logical.Upper (line layerNumber)
open Uniform2752.GiveUp.LogRows.Orders (Label Index pack)
open Uniform2752.Trees (Shape ht)
open Uniform2752.Salt (reach)
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

/-- Assign the alternating demand budgets along the numbered shape. -/
def FrameBudgetFollows (B : ℕ → ℕ) : (sh : Shape) → ResTree sh → ℕ → ℕ → Prop
  | .leaf _, _, j, T => B j = T
  | .join _ _ _ left right, (rho,L,R), j, T =>
    B j = T ∧ FrameBudgetFollows B left L (2*j) ((reach rho T+1)/2) ∧
      FrameBudgetFollows B right R (2*j+1) (reach rho T/2)

private def frameDescriptors (j : ℕ) : Shape → List (ℕ × Option ℕ)
  | .leaf _ => [(j,none)]
  | .join m _ _ a b => (j,some m) :: (frameDescriptors (2*j) a ++ frameDescriptors (2*j+1) b)

private def installedDescriptor (l : Layer) (j : ℕ) : ℕ × Option ℕ :=
  (j, if count l/2 ≤ j then none else some (modulus l j))

private def frameBudgetWeight (w : ℕ) (B : ℕ → ℕ) (d : ℕ × Option ℕ) : ℕ :=
  (if d.2.isNone then w else 1) * B d.1

private theorem all_frame_bill (w : ℕ) (positive : 1 ≤ w) (B : ℕ → ℕ) :
    ∀ (sh : Shape) (rho : ResTree sh) (j T : ℕ), FrameBudgetFollows B sh rho j T →
      ((frameDescriptors j sh).map (frameBudgetWeight w B)).sum = T + WShape w sh rho T
  | .leaf _, _, j, T, eq => by
    change w * B j = T + (w-1)*T
    rw [eq]
    have weight : w = 1 + (w-1) := by omega
    calc
      w*T = (1+(w-1))*T := congrArg (fun k => k*T) weight
      _ = _ := by rw [Nat.add_mul,Nat.one_mul]
  | .join _ _ _ a b, (rho,L,R), j, T, plan => by
    obtain ⟨here,left,right⟩ := plan
    have lsum := all_frame_bill w positive B a L (2*j) ((reach rho T+1)/2) left
    have rsum := all_frame_bill w positive B b R (2*j+1) (reach rho T/2) right
    rw [frameDescriptors,List.map_cons,List.sum_cons,List.map_append,List.sum_append,lsum,rsum]
    simp only [frameBudgetWeight,Option.isNone_some,Bool.false_eq_true,if_false,Nat.one_mul,here,WShape]
    omega

private theorem ht_layout_sort (l : Layer) :
    ((frameDescriptors 1 (ht (layerNumber l))).drop 1).mergeSort (fun a b => decide (a.1 ≤ b.1)) =
      (List.range' 2 (count l-2)).map (installedDescriptor l) := by
  cases l <;> decide +kernel

private theorem sum_permuted {α : Type} {xs ys : List α} (p : xs.Perm ys) (f : α → ℕ) :
    (xs.map f).sum = (ys.map f).sum := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp [Nat.add_left_comm]
  | trans _ _ left right => exact left.trans right

private theorem sum_range_frames (f : ℕ → ℕ) (a n : ℕ) :
    ((List.range' a n).map f).sum = ∑ j ∈ Finset.Ico a (a+n), f j := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.range'_concat,List.map_append,List.sum_append,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,Nat.one_mul,Nat.add_zero,ih]
    rw [show a+(n+1) = (a+n)+1 by omega,Finset.sum_Ico_succ_top (Nat.le_add_right a n)]

/-- The installed indices and their tip weights give the priced nonroot shape sum. -/
theorem ht_frame_budget_bill (l : Layer) (B : ℕ → ℕ) (rho : ResTree (ht (layerNumber l))) (T : ℕ)
    (assigned : FrameBudgetFollows B (ht (layerNumber l)) rho 1 T) :
    (∑ j ∈ Finset.Ico 2 (count l), frameQueryWeight l j * B j) =
      WShape (tipQueryCount l) (ht (layerNumber l)) rho T := by
  let weight := frameBudgetWeight (tipQueryCount l) B
  let descriptors := frameDescriptors 1 (ht (layerNumber l))
  have sorted := (List.mergeSort_perm (descriptors.drop 1) (fun a b => decide (a.1 ≤ b.1))).symm
  have perm : (descriptors.drop 1).Perm ((List.range' 2 (count l-2)).map (installedDescriptor l)) := by
    simpa only [descriptors,ht_layout_sort] using sorted
  have weights : weight ∘ installedDescriptor l = fun j => frameQueryWeight l j * B j := by
    funext j
    by_cases tip : count l/2 ≤ j <;> simp [weight,frameBudgetWeight,installedDescriptor,frameQueryWeight,tip]
  have countSum := sum_permuted perm weight
  rw [List.map_map,weights,sum_range_frames] at countSum
  have range : 2+(count l-2) = count l := by have := count_four l; omega
  rw [range] at countSum
  have whole := all_frame_bill (tipQueryCount l) (by cases l <;> decide) B _ rho 1 T assigned
  have head : (descriptors.map weight).sum = B 1 + ((descriptors.drop 1).map weight).sum := by
    cases l <;> rfl
  have root : B 1 = T := by cases l <;> exact assigned.1
  change (descriptors.map weight).sum = T + _ at whole
  rw [head,root,countSum] at whole
  exact Nat.add_left_cancel whole

/-- The physical lower search fits the priced HT shape bill once the cutoffs are supplied. -/
theorem ht_catalogue_search_bill {l : Layer} {I : Inputs} {h : Hash}
    {B cut : ℕ → ℕ} {M : ℕ → List Label} {qs : List Query} {offers : List (NativeOffer l I)}
    {indices : List Index} {carry : ℕ} {tag : Option Alias29.U2752.LogHeap.Logical.Heap}
    (tape : NativeOfferTape l I h H₀ qs offers) (cat : Catalog l I h M) (clock : CatalogueClock l M B cut)
    (rho : ResTree (ht (layerNumber l))) (assigned : FrameBudgetFollows B (ht (layerNumber l)) rho 1 (B 1))
    (order : indices <+: (line l M 1).allPairs.map pack)
    (early : ∀ x ∈ indices, x ∈ ((line l M 1).allPairs.map pack).take (B 1))
    (enough : offers.length ≤ indices.length)
    (statuses : NativeOfferStatuses l I h carry tag offers) (success : tag.isSome = true)
    (fixed : ∀ o ∈ offers, (o.state.getMem 0x18f0).toNat = carry) :
    qs.length ≤ WShape (tipQueryCount l) (ht (layerNumber l)) rho (B 1) + offers.length := by
  have bill := tape.catalogue_search_bill cat clock order early enough statuses success fixed
  rw [ht_frame_budget_bill l B rho (B 1) assigned] at bill
  exact bill

#print axioms ht_frame_budget_bill
#print axioms ht_catalogue_search_bill

end
end Alias29.U2752.LogCap.Price
