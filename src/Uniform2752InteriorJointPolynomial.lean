import Uniform2752InteriorJointMarginal

/-! JointPolynomial2752. Exact first factor by bounded degree updates. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Finset Contacts Contacts.Sieve Contacts.Sieve.Small Contacts.Sieve.Large
open Paths Batch Sites
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {ι : Type} [DecidableEq ι]

theorem insertOrd (w : ι → ℚ) (j : ℕ) (S : Finset ι) (x : ι) (hx : x ∉ S) :
    ordSum w (j+1) (insert x S) =
      ordSum w (j+1) S + ((j : ℚ)+1) * w x * ordSum w j S := by
  induction j generalizing S with
  | zero => simp [ordSum,sum_insert hx,add_comm]
  | succ j ih =>
    have e : (∑ y ∈ S, w y * ordSum w (j+1) ((insert x S).erase y)) =
        ordSum w (j+2) S + ((j : ℚ)+1) * w x * ordSum w (j+1) S := by
      rw [ordSum w (j+2) S,ordSum w (j+1) S,mul_sum,← sum_add_distrib]
      refine sum_congr rfl fun y hy => ?_
      have ne : x ≠ y := by rintro rfl; exact hx hy
      rw [erase_insert_of_ne ne,ih _ (fun h => hx (mem_of_mem_erase h))]
      ring
    rw [ordSum w (j+1+1) (insert x S),sum_insert hx,erase_insert hx,e,Nat.cast_succ]
    ring

def degreeRow (w : ι → ℚ) (k : ℕ) (S : Finset ι) :=
  List.ofFn fun i : Fin (k+1) => ordSum w i.val S

def cellAt (v : List ℚ) (j : ℕ) := v[j]?.getD 0

theorem degreeRead (w : ι → ℚ) (k : ℕ) (S : Finset ι) (j : ℕ) (hj : j ≤ k) :
    cellAt (degreeRow w k S) j = ordSum w j S := by
  simp [cellAt,degreeRow,List.getElem?_ofFn,show j < k+1 by omega]

def degreeStep (w : ι → ℚ) (k : ℕ) (x : ι) (v : List ℚ) :=
  List.ofFn fun i : Fin (k+1) => match i.val with
    | 0 => (1 : ℚ)
    | j+1 => cellAt v (j+1) + ((j : ℚ)+1) * w x * cellAt v j

theorem degreeFold (w : ι → ℚ) (k : ℕ) (l : List ι) (h : l.Nodup) :
    l.foldr (degreeStep w k) (degreeRow w k ∅) = degreeRow w k l.toFinset := by
  induction l with
  | nil => simp
  | cons x l ih =>
    obtain ⟨hx,hl⟩ := List.nodup_cons.mp h
    rw [List.foldr_cons,ih hl,List.toFinset_cons]
    unfold degreeStep
    change List.ofFn _ = List.ofFn (fun i : Fin (k+1) => ordSum w i.val (insert x l.toFinset))
    apply congrArg List.ofFn
    funext i
    rcases i with ⟨_|j,hj⟩
    · simp [ordSum]
    · change cellAt _ (j+1) + ((j : ℚ)+1) * w x * cellAt _ j =
        ordSum w (j+1) (insert x l.toFinset)
      rw [degreeRead w k l.toFinset (j+1) (by omega),degreeRead w k l.toFinset j (by omega),
        insertOrd w j l.toFinset x (by simpa using hx)]

def poly (w : ι → ℚ) (k : ℕ) (S : Finset ι) :=
  cellAt (S.toList.foldr (degreeStep w k) (degreeRow w k ∅)) k

theorem seqExact (A : Finset Arc) (c k : ℕ) (hk : k ≤ 28) (S : Finset Marker) :
    (∑ x, seqMass A c k S x) = poly (weight (gaps A)) k S / denominator c k := by
  have injx (x) (hx : x ∈ supported k S) : Function.Injective x :=
    (ordered_distinct (mem_filter.mp hx).1).2
  have inj : Set.InjOn (toSeq hk) (↑(supported k S) : Set (Fin k → Marker)) := by
    intro x hx y hy e
    simp only [toSeq, dif_pos (injx x hx), dif_pos (injx y hy), Sigma.mk.injEq,
      heq_eq_eq, Subtype.mk.injEq, true_and] at e
    exact e
  have eq : ∑ x ∈ supported k S, tupleWeight A c k x =
      ∑ y ∈ (supported k S).image (toSeq hk), seqMass A c k S y := by
    rw [sum_image inj]
    refine sum_congr rfl fun x hx => ?_
    simp only [toSeq, dif_pos (injx x hx)]
    unfold seqMass
    rw [dif_pos rfl]
    simp only [Fin.cast_eq_self, if_pos hx]
  unfold poly
  rw [degreeFold _ _ _ S.nodup_toList, toList_toFinset,degreeRead _ _ _ _ le_rfl,
    ← supported_sum, sum_div]
  change _ = ∑ x ∈ supported k S, tupleWeight A c k x
  rw [eq]
  symm
  refine sum_subset (subset_univ _) fun y _ miss => ?_
  rcases y with ⟨⟨j,hj⟩,p⟩
  by_cases e : j = k
  · subst j
    have absent : p.1 ∉ supported k S := fun hp =>
      miss (mem_image.mpr ⟨p.1,hp,by simp [toSeq,p.2]⟩)
    unfold seqMass
    rw [dif_pos rfl]
    simp [absent]
  · simp [seqMass,e]

variable {k : Fin 3} {q : ℕ}

def firstBill (d : Recipe k q) (a : Bucket q) : ℚ :=
  if d.raw.triple then 1 else
    poly (weight (gaps d.raw.largeArcs)) d.length
      (Sieve.Small.occupied d.firstFrame (Event.tapes k a) (d.raw.date.val+1)) /
      denominator d.budget d.length

theorem firstExact (d : Recipe k q) (a : Bucket q) (r : Ticket)
    (facts : d.raw.triple = false → d.FirstFacts a r) :
    (∑ x, d.firstMass a x) = firstBill d a := by
  cases h : d.raw.triple with
  | true =>
    simp only [Recipe.firstMass,firstBill,h,↓reduceIte]
    exact orderExact ∅ (by simp)
  | false =>
    simp only [Recipe.firstMass,firstBill,h,Bool.false_eq_true,↓reduceIte]
    exact seqExact _ _ _ (facts h).short _

#print axioms insertOrd
#print axioms degreeRead
#print axioms degreeFold
#print axioms seqExact
#print axioms firstExact
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
