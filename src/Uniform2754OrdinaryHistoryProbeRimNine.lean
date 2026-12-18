import Uniform2754OrdinaryHistoryProbeRimPrefix
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

namespace Rim
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
variable {a w : Path} {x y : Site} {n t i j : ℕ}

local instance rcCountProbe : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {S R : Finset Probe} {U : Span} {X : Leaves}

variable {u : StampKey w}

variable {J : Type} [Fintype J] (v : J → ℚ) (ranks : Ranks J)
    {P Q : Finset Probe}

theorem firstCount (w : Path) (lo : 36 ≤ t) (hi : t ≤ 44) :
    (univ.filter (fun b => firstOff b w=t)).card = 2^(43-t) := by
  rw [firstSet w lo hi,Fintype.card_piFinset]
  have h (i : Fin 8) : (bitMenu w t i).card = if t < 36+i.val then 2 else 1 := by
    unfold bitMenu
    split
    · rw [card_singleton,if_neg (by omega)]
    split
    · rw [card_singleton,if_neg (by omega)]
    rw [if_pos (by omega)]
    decide
  simp_rw [h]
  interval_cases t <;> decide
#print axioms firstCount

def respondAt (w : Path) (d : Draw J) (u : ℕ) : Probe → Prop
  | .later t _ => t ≤ u ∧ (u=t ∨ ranks.goal t≤ranks.helper d.2 t)
  | .last i => 44 ≤ u ∧ Masks.supplies
      ⟨w.site 44,d.1.1,d.1.2.1,ranks.column d.1⟩ (endAt w ranks.last) i
  | _ => False

omit [Fintype J] in
theorem byFirst (w : Path) (b : Center.Word) (d : Draw J) {q : Probe} (h : required q) :
    reacts ranks w b d q ↔ respondAt ranks w d (firstOff b w) q := by
  cases q with
  | early | cover => exact False.elim h
  | last i => rw [reacts,respondAt,alongIff le_rfl]
  | later t ys =>
    rw [reacts,respondAt,alongIff h.2.1.le]
    refine and_congr_right fun u => or_congr ?_ Iff.rfl
    rw [firstIff h.1 h.2.1.le,alongIff h.2.1.le]
    simp only [u,true_and,ne_of_lt h.2.1,false_or]

def allowed (w : Path) (e : Key) (d : Draw J) (u : ℕ) :=
  ∀ q ∈ tags e.2 36 e.1.program, ¬ (required q ∧ respondAt ranks w d u q)

omit [Fintype J] in
theorem quietIff (w : Path) (b : Center.Word) (e : Key) (d : Draw J) :
    b ∈ quiet ranks w e d ↔ allowed ranks w e d (firstOff b w) := by
  simp only [quiet,mem_filter,mem_univ,true_and,allowed]
  apply forall_congr'
  intro q
  exact forall_congr' fun _ => not_congr (and_congr_right (byFirst ranks w b d))
#print axioms quietIff

omit [Fintype J] in
theorem quietCount (w : Path) (e : Key) (d : Draw J) :
    (quiet ranks w e d).card =
      ∑ t ∈ Icc 36 44,if allowed ranks w e d t then 2^(43-t) else 0 := by
  let f := fun b => firstOff b w
  have h : ∀ b ∈ (univ : Finset Center.Word), f b ∈ Icc 36 44 :=
    fun b _ => mem_Icc.mpr ⟨(firstSpec b w).1,(firstSpec b w).2.1⟩
  have a : (quiet ranks w e d).card = ∑ b,if allowed ranks w e d (f b) then 1 else 0 := by
    simp [f,←quietIff,←sum_filter,filter_mem_eq_inter]
  rw [a,←sum_fiberwise_of_maps_to h]
  apply sum_congr rfl
  intro t ht
  have p := mem_Icc.mp ht
  calc
    _ = ∑ _b ∈ univ.filter (fun b => f b=t),if allowed ranks w e d t then 1 else 0 := by
      apply sum_congr rfl
      intro b hb
      rw [(mem_filter.mp hb).2]
    _ = _ := by
      rw [sum_const,nsmul_eq_mul,show (univ.filter (fun b => f b=t)).card = 2^(43-t)
        from firstCount w p.1 p.2]
      split <;> simp
#print axioms quietCount
end Rim
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
