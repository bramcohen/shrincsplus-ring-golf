import Uniform2754OrdinaryHistoryProbeOwnerJoint
import Uniform2754OrdinaryHistoryProbeSignedMix
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

section
section
section
section
namespace Seam.Assignment
open Signed
variable {D : Type} [DecidableEq D] {d : D} {S V : Finset D}

theorem splitOne (h : d ∉ S) (f : Finset D → ℚ) :
    (∑ U ∈ (insert d S).powerset,f U) =
      ∑ U ∈ S.powerset,(f U+f (insert d U)) := by
  have a : ({d} : Finset D).powerset={∅,{d}} := by
    rw [←insert_empty_eq d,powerset_insert]
    simp
  have b : Disjoint S {d} := by simp [h]
  rw [←singleton_union,union_comm,subPairs b,a]
  apply sum_congr rfl
  intro U _
  simp

def term (g : D → ℚ × ℚ) (S V U : Finset D) :=
  ∏ i ∈ S,if i ∈ U then (g i).2 else if i ∈ V then 0 else (g i).1

def contrib (g : D → ℚ × ℚ) (S V : Finset D) (f : ℕ → ℚ) (n : ℕ) :=
  ∑ U ∈ S.powerset,term g S V U * f (n+(U \ V).card)

def booked (g : D → ℚ × ℚ) (V : Finset D) (i : D) :=
  if i ∈ V then ((g i).2,(0:ℚ)) else g i

theorem addTerm (g : D → ℚ × ℚ) (V U : Finset D) (h : d ∉ S) :
    term g (insert d S) V (insert d U) = (g d).2 * term g S V U := by
  rw [term,prod_insert h,if_pos (mem_insert_self _ _),term]
  apply congrArg ((g d).2 * ·)
  apply prod_congr rfl
  intro i hi
  have e : i≠d := fun t => h (t ▸ hi)
  simp only [mem_insert,e,false_or]

theorem countStep (U V : Finset D) (h : d ∉ U) :
    ((insert d U) \ V).card = (U \ V).card + if d ∈ V then 0 else 1 := by
  by_cases k : d ∈ V
  · have e : (insert d U) \ V = U \ V := by ext x;simp;grind
    rw [e,if_pos k,add_zero]
  have e : (insert d U) \ V = insert d (U \ V) := by ext x;simp;grind
  rw [e,card_insert_of_notMem (fun l => h (mem_sdiff.mp l).1),if_neg k]

end Seam.Assignment
end

namespace Seam.Assignment
open Signed
variable {D : Type} [DecidableEq D] {d : D} {S V : Finset D}

theorem expandMix (g : D → ℚ × ℚ) (V : Finset D) (L : List D) (h : L.Nodup)
    (f : ℕ → ℚ) (n : ℕ) :
    mix (L.map (booked g V)) f n = contrib g L.toFinset V f n := by
  induction L generalizing n with
  | nil => simp [mix,contrib,term]
  | cons d L ih =>
    obtain ⟨hd,hl⟩ := List.nodup_cons.mp h
    have h0 : d ∉ L.toFinset := by simpa using hd
    rw [List.map_cons,mix,ih hl,ih hl,List.toFinset_cons,contrib,contrib,contrib,
      splitOne h0,mul_sum,mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro U hu
    have hm : d ∉ U := fun a => h0 (mem_powerset.mp hu a)
    rw [addTerm g V U h0,countStep U V hm,
      show term g (insert d L.toFinset) V U =
        (if d ∈ V then 0 else (g d).1)*term g L.toFinset V U from by
          rw [term,prod_insert h0,if_neg hm,term]]
    by_cases k : d ∈ V
    · simp only [booked,if_pos k,add_zero];ring
    simp only [booked,if_neg k,show n+1+(U \ V).card=n+((U \ V).card+1) by omega]
    ring

theorem termMask (g : D → ℚ × ℚ) (V U : Finset D) (h : V ⊆ S) :
    term g S V U = if V ⊆ U then term g S ∅ U else 0 := by
  split
  · rename_i k
    apply prod_congr rfl
    intro i _
    by_cases e : i ∈ V
    · rw [if_pos (k e),if_pos (k e)]
    simp [e]
  rename_i k
  obtain ⟨i,hi,hm⟩ := not_subset.mp k
  exact prod_eq_zero (h hi) (by simp [hm,hi])

end Seam.Assignment
end

namespace Seam.Assignment
open Reentry.Partial.Flex.Wide.History2754.Witness.Repeated.Overlap
variable {D E F N W : Type} [Fintype D] [Fintype E] [Fintype F] [Fintype N] [Fintype W]
  [DecidableEq D] [DecidableEq E] [DecidableEq F] [DecidableEq N] [DecidableEq W]
  {U : Finset D} {B : Finset E} {r : ℕ}


def earlyShared (x : Owners D E F N W) : Finset D :=
  univ.filter fun d => ∃ e,x.2.1 e=x.1 d

omit [Fintype F] [Fintype N] [Fintype W] [DecidableEq D] [DecidableEq E] [DecidableEq F]
    [DecidableEq W] in
theorem earlyCount (x : Owners D E F N W) : (earlyShared x).card = (whereShared x).card := by
  have key : (earlyShared x).image x.1 = (whereShared x).image x.2.1 := by
    ext i
    simp only [mem_image,earlyShared,whereShared,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨d,⟨e,k⟩,rfl⟩
      exact ⟨e,⟨d,k⟩,k⟩
    rintro ⟨e,⟨d,k⟩,rfl⟩
    exact ⟨d,⟨e,k⟩,k.symm⟩
  exact (card_image_of_injective _ x.1.injective).symm.trans
    ((congrArg card key).trans (card_image_of_injective _ x.2.1.injective))

omit [Fintype F] [Fintype N] [Fintype W] [DecidableEq D] [DecidableEq E] [DecidableEq F]
    [DecidableEq W] in
theorem earlyMay (x : Owners D E F N W) : earlyShared x ⊆ U ↔ mayShare U x := by
  constructor
  · exact fun h e d eq => h (mem_filter.mpr ⟨mem_univ _,e,eq⟩)
  intro h d hd
  obtain ⟨e,eq⟩ := (mem_filter.mp hd).2
  exact h e d eq

theorem fullRows (r : ℕ) :
    ((rows (univ : Finset D) E F N W r).filter fun x => earlyShared x ⊆ U) = rows U E F N W r := by
  ext x
  change x ∈ (rows (univ : Finset D) E F N W r).filter _ ↔ _
  rw [mem_filter,earlyMay]
  have h : mayShare univ x := fun _ _ _ => mem_univ _
  rw [rows,rows,mem_filter,mem_filter]
  simp only [mem_univ,h,true_and,and_comm]

end Seam.Assignment
end

namespace Seam.Assignment
open Reentry.Partial.Flex.Wide.History2754.Witness.Repeated.Overlap
variable {D E F N W : Type} [Fintype D] [Fintype E] [Fintype F] [Fintype N] [Fintype W]
  [DecidableEq D] [DecidableEq E] [DecidableEq F] [DecidableEq N] [DecidableEq W]
  {U : Finset D} {B : Finset E} {r : ℕ}


open Signed
theorem singleTerm (g : D → ℚ × ℚ) (f : ℕ → ℚ) (x : Owners D E F N W)
    (hx : x ∈ rows univ E F N W r) (U : Finset D) :
    term g univ (earlyShared x) U * f (0+(U \ earlyShared x).card) =
      if earlyShared x ⊆ U then term g univ ∅ U * f (U.card-r) else 0 := by
  have e : (earlyShared x).card=r := (earlyCount x).trans (mem_filter.mp hx).2.2
  rw [termMask g _ _ (subset_univ _)]
  split
  · rename_i h
    rw [zero_add,card_sdiff_of_subset h,e]
  rw [zero_mul]

theorem swapMasks (g : D → ℚ × ℚ) (L : List D) (h : L.Nodup) (all : L.toFinset=univ)
    (r : ℕ) (f : Owners D E F N W → ℕ → ℚ) :
    (∑ x ∈ rows (univ : Finset D) E F N W r, mix (L.map (booked g (earlyShared x))) (f x) 0) =
      ∑ U ∈ (univ : Finset D).powerset, term g univ ∅ U *
        ∑ x ∈ rows U E F N W r,f x (U.card-r) := by
  simp_rw [expandMix g _ L h,all,contrib]
  rw [sum_comm]
  apply sum_congr rfl
  intro U _
  conv_rhs => rw [←fullRows (U:=U),mul_sum,sum_filter]
  exact sum_congr rfl (fun x hx => singleTerm g (f x) x hx U)

end Seam.Assignment
end

namespace Seam.Assignment
open Reentry.Partial.Flex.Wide.History2754.Witness.Repeated.Overlap
variable {D E F N W : Type} [Fintype D] [Fintype E] [Fintype F] [Fintype N] [Fintype W]
  [DecidableEq D] [DecidableEq E] [DecidableEq F] [DecidableEq N] [DecidableEq W]
  {U : Finset D} {B : Finset E} {r : ℕ}


open Signed

def bill (d e l m r : ℕ) (cs : List Block) (f : ℕ → ℕ → ℚ) (i : ℕ) :=
  let n := d + (e - r)
  ((i.choose r * e.descFactorial r * n.factorial * m.descFactorial l : ℕ) : ℚ) *
    aggregate cs (fun a k => if a=n then f (i-r) k else 0)

theorem contract (g : D → ℚ × ℚ) (L : List D) (h : L.Nodup) (all : L.toFinset=univ)
    (r : ℕ) {w : N → ℚ} {z : N → ℕ} {cs : List Block} (part : Partition w z univ cs)
    (f : ℕ → ℕ → ℚ) :
    (∑ x ∈ rows (univ : Finset D) E F N W r, mix (L.map (booked g (earlyShared x)))
      (fun i => (∏ j ∈ support x,w j) * f i (∑ j ∈ support x,z j)) 0) =
    mix (L.map g) (bill (Fintype.card D) (Fintype.card E) (Fintype.card F)
      (Fintype.card W) r cs f) 0 := by
  have k : booked g ∅ = g := by funext i;simp [booked]
  rw [swapMasks g L h all]
  conv_rhs =>
    arg 1
    rw [←k]
  rw [expandMix g ∅ L h,all,contrib]
  apply sum_congr rfl
  intro U _
  rw [joint U E F W r part (f (U.card-r)),sdiff_empty,zero_add]
  rfl

end Seam.Assignment
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
