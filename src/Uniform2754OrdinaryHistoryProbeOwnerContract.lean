import Uniform2754OrdinaryHistoryProbeOwnerActive
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.Assignment
open Reentry.Partial.Flex.Wide.History2754.Witness.Repeated.Overlap
section
section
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
end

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
end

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
