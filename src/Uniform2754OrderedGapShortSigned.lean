import Uniform2754ChainPrefixProofProfileInt
import Uniform2754ChainPrefixProofShortManual
import Uniform2754ChainPrefixProofShortProject
import Uniform2754OrderedGapFolded

-- Uniform2754OrderedGapShortMenu
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Ending
open Contacts Paths Batch Finset _root_.Alias29.CDF
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 15000
variable (b : Fin 11) (c u k : ℕ) (p : Bool → ℕ) (m : Mask) (t : Quad) (R : ℕ)

def fromSlot (i : Fin 4) :=
  if i.val < starts u b.val then 0 else shortOff b c t R i

def available (a : Bool) :=
  if a then fromSlot b c u t R 2 + fromSlot b c u t R 3
  else fromSlot b c u t R 0 + fromSlot b c u t R 1

theorem from_slot (h : ∀ i, t i ≤ cap b.val+1) (i : Fin 4) (a : Bool) :
    ((slotList (starts u b.val) i).map (shortField b c .pending (some a) t R)).sum =
    if a=side i then fromSlot b c u t R i else 0 := by
  by_cases off : i.val < starts u b.val
  · simp [slotList,fromSlot,off]
  rw [fromSlot,if_neg off,←shortOffEq b c t R h]
  by_cases y : a=side i
  · simp [slotList,sDigit,off,y]
  simp only [slotList,if_neg off,if_neg y]
  apply List.sum_eq_zero
  intro r hr
  obtain ⟨w,e,rfl⟩ := List.mem_map.mp hr
  simp [shortField,mass16,tagsSlot i w e,y]

theorem available_eq (h : ∀ i, t i ≤ cap b.val+1) (a : Bool) :
    shortBooth b c u (fun _ => false) none .pending (some a) t R = available b c u t R a := by
  simp only [shortBooth,offers,menuSlots,List.map_cons,List.sum_cons,List.map_append,List.sum_append,
    from_slot b c u t R h]
  have dark : shortField b c .pending (some a) t R (.plain .dark)=0 := by
    simp [shortField,mass16,band,Choice.shape]
  rw [dark]
  have y : side 0 = false ∧ side 1 = false ∧ side 2 = true ∧ side 3 = true := by decide
  cases a <;> simp only [available,y.1,y.2.1,y.2.2.1,y.2.2.2,if_true,Bool.true_eq_false,
    Bool.false_eq_true,if_false,zero_add,add_zero]

def required (d : Masks.Mask) (i : Fin 4) :=
  if d i then (if i.val < starts u b.val then 0 else
    128*radix b.val * (16*radix b.val+shortOff b c t R i)) else 2

theorem required_eq (h : ∀ i,t i ≤ cap b.val+1) (i : Fin 4) (hi : i∈m → i.val ≤ c) :
    (∑ x, item b c u m t R i x) = required b c u t R (masksEquiv m) i := by
  by_cases e : b.val=0
  · have off : i.val < starts u b.val := by simp [starts,e,i.isLt]
    by_cases z : i∈m <;>
      simp [item,shortBooth,offers,z,off,required,masksEquiv]
  rw [itemSum b c u m t R h i hi (by omega)]
  simp [required,masksEquiv,shortOffEq b c t R h]

def compact (d : Masks.Mask) :=
  (p true).descFactorial (roleCount d true) * (p false).descFactorial (roleCount d false) *
  (cutCenter b c t R ^ k *
    (available b c u t R true ^ (p true-roleCount d true) *
     available b c u t R false ^ (p false-roleCount d false))) *
  (required b c u t R d 0 * (required b c u t R d 1 *
    (required b c u t R d 2 * required b c u t R d 3)))

theorem grouped_compact (h : ∀ i,t i≤cap b.val+1) (hm : ∀ j∈m,j.val≤c) :
    groupedTerm b c u k p m t R = compact b c u k p t R (masksEquiv m) := by
  have y (i : Fin 4) := required_eq b c u m t R h i (hm i)
  simp only [groupedTerm,fees,room,roleCountEq,y,available_eq b c u t R h,
    centerAmount b c u t R h,Fintype.prod_bool,Fin.prod_univ_succ,Fin.prod_univ_zero,mul_one,compact]
  rfl

def compactEntry (d : Mask) (s : Quad) (x : Masks.Mask) : ℤ :=
  orientInt (fixedMask c d) x * ((if m.Nonempty then 1 else 4 : ℤ) *
    compact b c u k p (clipped b c s) R (masksEquiv m))

def compactTotal (d : Mask) :=
  projectTotal b.val fun x y z w =>
    let s : Quad := ![x,y,z,w]
    compactEntry b c u k p m R d s (markSlot b.val s)

theorem partial_compact (d : Mask) (hm : ∀ j∈m,j.val≤c) :
    codePartial b c u k p d m R = compactTotal b c u k p m R d := by
  have h (s : Quad) (_ : ∀ j,s j ≤ cap b.val+1) :
      compactEntry b c u k p m R d s (markSlot b.val s) =
        compactEntry b c u k p m R d ![s 0,s 1,s 2,s 3] (markSlot b.val ![s 0,s 1,s 2,s 3]) := by
    have e : (![s 0,s 1,s 2,s 3] : Quad) = s := by funext i;fin_cases i <;> rfl
    rw [e]
  unfold compactTotal
  rw [←projectBounded b.val (compactEntry b c u k p m R d) _ h]
  rw [codePartial,sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  have lim (j) : testShort b c a x j ≤ cap b.val+1 := by
    have e : vec b.val a j ≤ cap b.val := Paths.bounded b.val a _
    unfold testShort testRank
    split <;> omega
  rw [compactEntry,clippedTest,←grouped_compact b c u k p m _ R lim hm,
    ←foldFour, Nat.cast_sum,mul_sum,mul_sum]

#print axioms partial_compact
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Ending

-- Uniform2754OrderedGapShortSigned
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single
open Contacts Paths Batch Finset Prefix.Mixed Prefix.Mixed.Ending
open scoped Classical
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 15000

def shortSigned (u : ℕ) (b : Fin 11) (c k : ℕ) (i : Bool) (x y : ℕ) : ℤ :=
  ∑ d : Mask, if fits c d then codePartial b c u k (counts x y) d (needMask i d) 1 else 0

theorem short_signed (u n : ℕ) (b : Fin 11) (c k : ℕ) (i : Bool) (x y : ℕ) :
    shortCell u n b c k i (fun _ => 1) x y =
      (shortSigned u b c k i x y:ℚ) / denominator b.val (populationSize k (counts x y)) := by
  have atOne (f : Bits 4) (d : Mask) :
      atPoint b c u k (stencil b.val f) d (needMask i d) (fun _ => 1) 1 (counts x y) 0 =
      (avg fun a : Fin (radix b.val) => ∑ z : Masks.Mask,
        orientation (fixedMask c d) z * ((1 / discount (needMask i d)) * 1 *
          tallyProduct u b.val n k (counts x y) (needMask i d) (stencil b.val f) c
            (fun r => stripAt b c r a z))) := by
    rw [←constantLoad _ _ _ _ _ _ _ _ _ _ n]
    simp [atPoint,singleStay]
  unfold shortCell
  simp only [←atOne]
  rw [shortSigned,Int.cast_sum,sum_div]
  unfold avg
  rw [sum_comm,sum_div]
  refine sum_congr rfl fun d _ => ?_
  rw [←mul_sum, mul_div_assoc]
  change Masks.ind (fits c d) * profile b c u k d (needMask i d) 1 (counts x y) = _
  rw [show (1:ℚ) = ((1:ℕ):ℚ) by exact Nat.cast_one.symm,profileInt]
  by_cases h : fits c d <;> simp [Masks.ind,h]

/-- A single integer comparison prices the full transformed terminal lane. -/
theorem short_kernel_bound (u n : ℕ) (b : Fin 11) (c k : ℕ) (i : Bool)
    {p t r : ℕ}
    (guard : Forward.folded (shortSigned u b c k i) p t * 2^61 ≤
      r * 32^p * 16^t * denominator b.val (k+p+t)) :
    shortKernel u n b c k i p t ≤
      _root_.Uniform2754.Small.Packed.Columns.Directed.raw p t r := by
  have pos : 0 < radix b.val := by fin_cases b <;> decide +kernel
  unfold shortKernel
  refine Forward.normalized (by unfold denominator;positivity) ?_ guard
  intro j hj
  apply Forward.clipped
  rw [short_signed]
  have h : populationSize k (counts j (p-j+t)) = k+p+t := by
    simp only [populationSize,counts,if_true,Bool.false_eq_true,if_false]
    omega
  rw [h]

def shortTableInt (u : ℕ) (b : Fin 11) (c k : ℕ) (i : Bool) (x y : ℕ) : ℤ :=
  ∑ d : Mask, if fits c d then
    compactTotal b c u k (counts x y) (needMask i d) 1 d else 0

theorem short_table (u n : ℕ) (b : Fin 11) (c k : ℕ) (i : Bool) (x y : ℕ) :
    shortCell u n b c k i (fun _ => 1) x y =
      (shortTableInt u b c k i x y:ℚ) / denominator b.val (k+x+y) := by
  rw [short_signed]
  have h : shortSigned u b c k i x y = shortTableInt u b c k i x y := by
    apply sum_congr rfl
    intro d _
    split
    · exact partial_compact b c u k (counts x y) (needMask i d) 1 d (scope c d i ‹_›)
    · rfl
  rw [h]
  rfl

#print axioms short_table
#print axioms short_kernel_bound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single
