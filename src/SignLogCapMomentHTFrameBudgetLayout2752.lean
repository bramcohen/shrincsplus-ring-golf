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


/-- Each join has enough catalogue discoveries at the ideal cutoff for its
recursively assigned demand. -/
def FrameCutoffSupply (l : Layer) (M : ℕ → List Label) :
    (sh : Shape) → ResTree sh → ℕ → ℕ → Prop
  | .leaf _, _, _, _ => True
  | .join _ _ _ a b, (rho,L,R), j, T =>
    T ≤ ((line l M j).past (reach rho T)).length ∧
      FrameCutoffSupply l M a L (2*j) ((reach rho T+1)/2) ∧
      FrameCutoffSupply l M b R (2*j+1) (reach rho T/2)

private structure DemandRow where
  frame : ℕ
  demand : ℕ
  cut : Option ℕ

private def demandRows : (sh : Shape) → ResTree sh → ℕ → ℕ → List DemandRow
  | .leaf _, _, j, T => [⟨j,T,none⟩]
  | .join _ _ _ a b, (rho,L,R), j, T =>
    let s := reach rho T
    ⟨j,T,some s⟩ :: (demandRows a L (2*j) ((s+1)/2) ++ demandRows b R (2*j+1) (s/2))

private theorem demand_row_frames :
    ∀ (sh : Shape) (rho : ResTree sh) (j T : ℕ),
      (demandRows sh rho j T).map (fun r => (r.frame,r.cut.isSome)) =
        (frameDescriptors j sh).map (fun r => (r.1,r.2.isSome))
  | .leaf _, _, _, _ => rfl
  | .join _ _ _ a b, (rho,L,R), j, T => by
    simp only [demandRows,frameDescriptors,List.map_cons,List.map_append,Option.isSome_some,
      demand_row_frames a L,demand_row_frames b R]

private theorem installed_demand_row_frames (l : Layer) (rho : ResTree (ht (layerNumber l))) (T : ℕ) :
    ((demandRows (ht (layerNumber l)) rho 1 T).map (fun r => (r.frame,r.cut.isSome))).Perm
      ((List.range' 1 (count l-1)).map (fun j => (j,decide (j < count l/2)))) := by
  rw [demand_row_frames]
  let xs := frameDescriptors 1 (ht (layerNumber l))
  have tail : (xs.drop 1).Perm ((List.range' 2 (count l-2)).map (installedDescriptor l)) := by
    rw [← ht_layout_sort]
    exact (List.mergeSort_perm _ _).symm
  have full : xs.Perm
      ((List.range' 1 (count l-1)).map (installedDescriptor l)) := by
    have lhs : xs = installedDescriptor l 1 :: xs.drop 1 := by cases l <;> rfl
    have rhs : (List.range' 1 (count l-1)).map (installedDescriptor l) =
        installedDescriptor l 1 :: (List.range' 2 (count l-2)).map (installedDescriptor l) := by
      cases l <;> rfl
    rw [lhs,rhs]
    exact tail.cons _
  have out := full.map (fun r => (r.1,r.2.isSome))
  rw [List.map_map] at out
  have project : (fun r : ℕ × Option ℕ => (r.1,r.2.isSome)) ∘ installedDescriptor l =
      fun j => (j,decide (j < count l/2)) := by
    funext j
    by_cases h : j < count l/2
    · simp [installedDescriptor,h,not_le.mpr h]
    · simp [installedDescriptor,h,le_of_not_gt h]
  rwa [project] at out

private def findDemandRow (rows : List DemandRow) (j : ℕ) : Option DemandRow :=
  rows.find? (fun r => decide (r.frame = j))

private theorem findDemandRow_eq {rows : List DemandRow} (unique : (rows.map DemandRow.frame).Nodup)
    {r : DemandRow} (member : r ∈ rows) : findDemandRow rows r.frame = some r := by
  induction rows with
  | nil => cases member
  | cons head tail ih =>
    obtain ⟨fresh,distinct⟩ := List.nodup_cons.mp unique
    rcases List.mem_cons.mp member with h | rest
    · subst r
      simp [findDemandRow]
    · have different : head.frame ≠ r.frame := by
        intro h
        exact fresh (List.mem_map.mpr ⟨r,rest,h.symm⟩)
      simpa [findDemandRow,different] using ih distinct rest

private theorem follows_root_demand (B : ℕ → ℕ) (sh : Shape) (rho : ResTree sh)
    (j T : ℕ) (h : FrameBudgetFollows B sh rho j T) : B j = T := by
  cases sh with
  | leaf => exact h
  | join =>
    obtain ⟨t,L,R⟩ := rho
    exact h.1

private theorem demand_rows_sound (l : Layer) (M : ℕ → List Label) (B cut : ℕ → ℕ) :
    ∀ (sh : Shape) (rho : ResTree sh) (j T : ℕ),
      FrameCutoffSupply l M sh rho j T →
      (∀ r ∈ demandRows sh rho j T, B r.frame = r.demand ∧ cut r.frame = r.cut.getD 0) →
      FrameBudgetFollows B sh rho j T ∧
        ∀ r ∈ demandRows sh rho j T, r.cut.isSome = true →
          B r.frame ≤ ((line l M r.frame).past (cut r.frame)).length ∧
          (cut r.frame+1)/2 ≤ B (2*r.frame) ∧ cut r.frame/2 ≤ B (2*r.frame+1)
  | .leaf _, _, j, T, _, lookup => by
    refine ⟨(lookup ⟨j,T,none⟩ (by simp [demandRows])).1,?_⟩
    intro r member internal
    simp only [demandRows,List.mem_singleton] at member
    subst r
    cases internal
  | .join _ _ _ a b, (rho,L,R), j, T, supplied, lookup => by
    let s := reach rho T
    obtain ⟨here,left,right⟩ := supplied
    have current : B j = T ∧ cut j = s :=
      lookup ⟨j,T,some s⟩ (by simp [demandRows,s])
    have la := demand_rows_sound l M B cut a L (2*j) ((s+1)/2) left
      (fun r hr => lookup r (List.mem_cons_of_mem _ (List.mem_append_left _ hr)))
    have rb := demand_rows_sound l M B cut b R (2*j+1) (s/2) right
      (fun r hr => lookup r (List.mem_cons_of_mem _ (List.mem_append_right _ hr)))
    refine ⟨⟨current.1,la.1,rb.1⟩,?_⟩
    intro r member internal
    simp only [demandRows,List.mem_cons,List.mem_append] at member
    rcases member with h | h | h
    · subst r
      have leftDemand := follows_root_demand B a L (2*j) ((s+1)/2) la.1
      have rightDemand := follows_root_demand B b R (2*j+1) (s/2) rb.1
      change B j ≤ ((line l M j).past (cut j)).length ∧
        (cut j+1)/2 ≤ B (2*j) ∧ cut j/2 ≤ B (2*j+1)
      rw [current.1,current.2,leftDemand,rightDemand]
      exact ⟨here,le_rfl,le_rfl⟩
    · exact la.2 r h internal
    · exact rb.2 r h internal

/-- Assemble one table of frame demands and cutoffs for the record bill. -/
theorem ht_clock_of_supplied_joins (l : Layer) (M : ℕ → List Label)
    (rho : ResTree (ht (layerNumber l))) (T : ℕ)
    (supplied : FrameCutoffSupply l M (ht (layerNumber l)) rho 1 T) :
    ∃ B cut, B 1 = T ∧ FrameBudgetFollows B (ht (layerNumber l)) rho 1 T ∧
      CatalogueClock l M B cut := by
  let rows := demandRows (ht (layerNumber l)) rho 1 T
  have perm := installed_demand_row_frames l rho T
  have keyPerm := perm.map Prod.fst
  simp only [List.map_map,Function.comp_def] at keyPerm
  have keys : (rows.map DemandRow.frame).Perm (List.range' 1 (count l-1)) := by
    simpa only [rows,List.map_id_fun',id_eq] using keyPerm
  have unique : (rows.map DemandRow.frame).Nodup := keys.nodup_iff.mpr (List.nodup_range')
  let B := fun j => ((findDemandRow rows j).map DemandRow.demand).getD 0
  let cut := fun j => ((findDemandRow rows j).bind DemandRow.cut).getD 0
  have lookup (r : DemandRow) (member : r ∈ rows) : B r.frame = r.demand ∧ cut r.frame = r.cut.getD 0 := by
    simp [B,cut,findDemandRow_eq unique member]
  obtain ⟨follows,good⟩ := demand_rows_sound l M B cut _ rho 1 T supplied lookup
  have root := follows_root_demand B _ rho 1 T follows
  have atJoin (j : ℕ) (lo : 1 ≤ j) (hi : j < count l/2) :
      B j ≤ ((line l M j).past (cut j)).length ∧
      (cut j+1)/2 ≤ B (2*j) ∧ cut j/2 ≤ B (2*j+1) := by
    have member : (j,true) ∈ (List.range' 1 (count l-1)).map
        (fun k => (k,decide (k < count l/2))) := by
      refine List.mem_map.mpr ⟨j,List.mem_range'_1.mpr ⟨lo,?_⟩,by simp [hi]⟩
      omega
    obtain ⟨r,hr,eq⟩ := List.mem_map.mp (perm.mem_iff.mpr member)
    have supplies := good r hr (congrArg Prod.snd eq)
    have frame : r.frame = j := congrArg Prod.fst eq
    rw [frame] at supplies
    exact supplies
  exact ⟨B,cut,root,follows,⟨fun j lo hi => (atJoin j lo hi).1,
    fun j lo hi => (atJoin j lo hi).2.1,fun j lo hi => (atJoin j lo hi).2.2⟩⟩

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
#print axioms ht_clock_of_supplied_joins
#print axioms ht_catalogue_search_bill

end
end Alias29.U2752.LogCap.Price
