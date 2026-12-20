import Uniform2754HighSourceOrderedEventOrdTransferTwo
import Uniform2754HighSourceOrderedEventOrdTransferSupport

/-! Use only reachable rows. This gives finite support at each date
without imposing an external cutoff on hidden multiplicities. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
open Finset RunChain
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 20000
namespace RequestForest
open ForestMass
local instance : DecidableEq RequestRow := Classical.typeDecidableEq _

def pairedSlice (U : Slice) : Prop :=
  ∀ x ∈ U, sh x ∈ U ∨ ∃ y ∈ U, sh y = x

def blankRow := pureWord ∅

variable (R : ℕ → Slice)

def childrenAt (t : ℕ) (x : RequestRow) (U : Slice) : Finset RequestRow :=
  (routes R (twoDays t x (pureWord U)) t x).toFinset.filter
    fun y => U = y.marks ∧ pairedSlice U ∧ (t+1 < 10 → U = ∅)

def reachable : ℕ → Finset RequestRow
  | 0 => {blankRow}
  | t+1 => (reachable t).biUnion fun x => univ.biUnion (childrenAt R t x)

private theorem through_choices {α β : Type} [DecidableEq α] [Fintype β]
    (s : Finset α) (k : α → β → Finset α) (y : α) :
    y ∈ s.biUnion (fun x => univ.biUnion (k x)) ↔ ∃ x ∈ s, ∃ u, y ∈ k x u := by
  simp only [mem_biUnion,mem_univ,true_and]

theorem reaches (t : ℕ) {P : Finset Pin} {x y : RequestRow}
    (hx : x ∈ reachable R t) (hy : y ∈ routes R P t x)
    (h : ∀ i, (t,i) ∈ P ↔ i ∈ x.marks) (k : ∀ i, (t+1,i) ∈ P ↔ i ∈ y.marks)
    (hp : pairedSlice y.marks) (hz : t+1 < 10 → y.marks = ∅) :
    y ∈ reachable R (t+1) := by
  rw [reachable,through_choices _ (childrenAt R t)]
  refine ⟨x,hx,y.marks,mem_filter.mpr ⟨List.mem_toFinset.mpr ?_,rfl,hp,hz⟩⟩
  rw [routes_eq R P t x (pureWord y.marks) h k] at hy
  exact hy

theorem reachable_properties (t : ℕ) {x : RequestRow} (hx : x ∈ reachable R t) :
    Separated (R t) x ∧ pairedSlice x.marks ∧ (t < 10 → x.marks = ∅) := by
  cases t with
  | zero =>
    simp only [reachable,mem_singleton] at hx
    subst x
    exact ⟨⟨by simp [blankRow,pureWord],fun _ _ => rfl⟩,by simp [blankRow,pureWord,pairedSlice],
      fun _ => rfl⟩
  | succ t =>
    rw [reachable,through_choices _ (childrenAt R t)] at hx
    obtain ⟨y,_,U,hu⟩ := hx
    obtain ⟨hr,he,hp,hz⟩ := mem_filter.mp hu
    subst U
    exact ⟨(route_separated R _ t (List.mem_toFinset.mp hr)
      (day1 t y (pureWord x.marks))).1,hp,hz⟩

private theorem skip_slots (P : Finset Pin) (t : ℕ) (s : List (Site × Bool))
    (h : ∀ p ∈ s, p.2 = false) : blankRow ∈ enumerateRows R P t s := by
  induction s with
  | nil => exact List.mem_singleton.mpr rfl
  | cons p s ih =>
    obtain ⟨i,r⟩ := p
    have hr : r = false := h _ (List.mem_cons_self)
    subst r
    rw [enumerateRows]
    exact List.mem_flatMap.mpr ⟨blankRow,ih (fun _ hp => h _ (List.mem_cons_of_mem _ hp)),
      by simp [takeFork]⟩

theorem skip_all (P : Finset Pin) (t : ℕ) : blankRow ∈ routes R P t blankRow := by
  apply skip_slots
  simp [slots,blankRow,pureWord]

theorem reachable_blank (t : ℕ) : blankRow ∈ reachable R t := by
  induction t with
  | zero => simp [reachable]
  | succ t ih =>
    exact reaches R t ih (skip_all R ∅ t) (by simp [blankRow,pureWord])
      (by simp [blankRow,pureWord]) (by simp [blankRow,pureWord,pairedSlice]) (fun _ => rfl)

#print axioms reachable_properties
#print axioms reachable_blank
end RequestForest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
