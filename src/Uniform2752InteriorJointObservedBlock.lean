import Uniform2752InteriorJointPaddingLaw

/-! JointObservedBlock2752. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History.Sites
open Finset Contacts Paths Batch Law
open Uniform2752InteriorBandCore.Exact (Atom combine live)
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
def foldAtoms {α : Type} (f : α → Atom) (xs : List α) : Atom :=
  xs.foldr (fun x y => combine (f x) y) (15,0,1)

theorem foldBits {α : Type} (f : α → Atom) (xs : List α) (j : Fin 4) :
    (foldAtoms f xs).1.val.testBit j.val = true ↔
      ∀ x ∈ xs, (f x).1.val.testBit j.val = true := by
  induction xs with
  | nil =>
    have h : ∀ i : Fin 4, (15:Nat).testBit i.val = true := by decide
    exact iff_of_true (h j) (by simp)
  | cons x xs ih =>
    change ((f x).1.val &&& (foldAtoms f xs).1.val).testBit j.val = true ↔ _
    rw [Nat.testBit_and,Bool.and_eq_true,ih,List.forall_mem_cons]
#print axioms foldBits

theorem foldTotals {α : Type} [DecidableEq α] (f : α → Atom) (xs : List α)
    (nd : xs.Nodup) (one : ∀ x, (f x).2.2 = 1) :
    (foldAtoms f xs).2 = (∑ x ∈ xs.toFinset, (f x).2.1,1) := by
  induction xs with
  | nil => simp [foldAtoms]
  | cons x xs ih =>
    obtain ⟨out,rest⟩ := List.nodup_cons.mp nd
    change ((f x).2.1 + (foldAtoms f xs).2.1,(f x).2.2 * (foldAtoms f xs).2.2) = _
    rw [ih rest,one,List.toFinset_cons,sum_insert (by simpa using out)]
    simp

variable {q : ℕ} (k : Fin 3) (a : Bucket q) (r : Ticket) (b : Fin 11)
local notation "T" => 4*b.val
local notation "B" => BlockNames k a r T

def blockAtom : Atom := (physicalMask k a r b,(centersAt k a r (T+4)).card,1)

theorem observedBlock (xs : List B) (nd : xs.Nodup) (allIn : ∀ u, u ∈ xs)
    (w : B → Fin 16) (hw : ∀ u, Padded k a r T u (w u)) :
    foldAtoms (fun u => observed k a r b u (w u)) xs = blockAtom k a r b := by
  let f := fun u => observed k a r b u (w u)
  apply Prod.ext
  · apply unpackFour.injective
    funext j
    apply Bool.eq_iff_iff.mpr
    change (foldAtoms f xs).1.val.testBit j.val = true ↔
      (physicalMask k a r b).val.testBit j.val = true
    rw [foldBits,physicalRank k a r b w hw]
    exact ⟨fun h u => h u (allIn u), fun h u _ => h u⟩
  change (foldAtoms f xs).2 = _
  rw [foldTotals f xs nd (fun _ => rfl)]
  let C := centersAt k a r (T+4)
  let lab := blockLabel k a r T
  let E := xs.toFinset.filter fun u => lab u ∈ C
  have image : E.image lab = C := by
    ext l
    constructor
    · intro h
      obtain ⟨u,hu,rfl⟩ := mem_image.mp h
      exact (mem_filter.mp hu).2
    intro h
    obtain ⟨u,eq⟩ := centerToken k a r b 4 le_rfl l h
    exact mem_image.mpr ⟨u,mem_filter.mpr ⟨List.mem_toFinset.mpr (allIn u),eq.symm ▸ h⟩,eq⟩
  have card : E.card = C.card := by
    rw [← image,card_image_of_injective _ (blockInjective k a r T)]
  have val (u : B) : (f u).2.1 = if lab u ∈ C then 1 else 0 := by
    have e : (f u).2.1 = 1 ↔ lab u ∈ C := physicalEnd k a r b u _ (hw u)
    have le : (f u).2.1 ≤ 1 := Bool.toNat_le _
    split
    · exact e.mpr (by assumption)
    · rename_i miss
      have ne : (f u).2.1 ≠ 1 := fun h => miss (e.mp h)
      omega
  change (∑ u ∈ xs.toFinset, (f u).2.1,1) = (C.card,1)
  simp_rw [val]
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact congrArg (fun n => (n,1)) card

theorem paddedAverage (xs : List B) (nd : xs.Nodup) (allIn : ∀ u, u ∈ xs) (F : Atom → ℚ) :
    avg (fun w : B → Fin 16 =>
      (∏ u, if Padded k a r T u (w u) then (1:ℚ) else 0) *
      F (foldAtoms (fun u => observed k a r b u (w u)) xs)) =
    (∏ u, 1 / (2:ℚ)^(activeDays k a r T u).card) * F (blockAtom k a r b) := by
  rw [← paddingProduct k a r T,← avg_times]
  apply congrArg avg
  funext w
  by_cases h : ∀ u, Padded k a r T u (w u)
  · rw [observedBlock k a r b xs nd allIn w h]
  obtain ⟨u,hu⟩ := not_forall.mp h
  rw [prod_eq_zero (mem_univ u) (if_neg hu),zero_mul,zero_mul]

#print axioms paddedAverage
#print axioms foldTotals
#print axioms observedBlock
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History.Sites
