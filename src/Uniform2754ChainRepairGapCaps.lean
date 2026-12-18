import Uniform2754ChainRepairGapLevels
import Uniform2754ChainRepairGapValues
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Forest
open Paired
variable {b c : ℕ} {g h : Fin n → Status} {T : Finset (Fin n)}

theorem Change.count (q : Change b c g h T) :
    (univ.filter fun a => 4<tier b c (h a)).card ≤ high b c g T.card ∧
    (univ.filter fun a => 2<tier b c (h a)).card ≤ high b c g T.card + mid b c g T.card := by
  let A := T.filter fun i => 2<tier b c (h i)
  let B := A ∪ star b g 1 ∪ star b g 2
  let C := if c=0 then star b g 3 else ∅
  have capA : A.card ≤ min 1 T.card :=
    le_min (card_le_one.mpr fun i m j l =>
      q.once i (mem_filter.mp m).1 j (mem_filter.mp l).1 (mem_filter.mp m).2 (mem_filter.mp l).2)
      (card_le_card (filter_subset _ _))
  have hB : B.card  ≤  min 1 T.card + (star b g 1).card + (star b g 2).card :=
    (card_union_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans
      (Nat.add_le_add_right capA _)) _)
  have hC : (B ∪ C).card  ≤  min 1 T.card + (star b g 1).card + (star b g 2).card +
      (if c=0 then (star b g 3).card else 0) := by
    refine (card_union_le _ _).trans (Nat.add_le_add hB ?_)
    unfold C;split <;> simp
  have sub (a : Fin n) (u : 2<tier b c (h a)) : a∈B ∨
      (4≥tier b c (h a) ∧ a∈C) := by
    by_cases v : a∈T
    · exact Or.inl (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨v,u⟩)))
    obtain ⟨eq,off⟩ := q.quiet a v
    have e := tierOlder (c:=c) (q.legal.1 a) off
    rw [eq] at u ⊢
    by_cases s : 4<tier b c (g a)
    · left
      obtain ⟨p,t⟩ := e.1 s
      simp [B,star,ageCohort,t,p]
    obtain ⟨m,f,z⟩ := (e.2.1 u).resolve_left s
    exact Or.inr ⟨by omega,by simp [C,m,star,ageCohort,f,z]⟩
  have v := card_le_card (show (univ.filter fun a => 4<tier b c (h a)) ⊆ B from by
    intro a m
    have l := (mem_filter.mp m).2
    exact (sub a (by omega)).resolve_right fun t => (not_le.mpr l) t.1)
  have w := card_le_card (show (univ.filter fun a => 2<tier b c (h a)) ⊆ B∪C from by
    intro a m
    exact mem_union.mpr ((sub a (mem_filter.mp m).2).imp_right And.right))
  have fit (j : ℕ) (l : 1 ≤ j) :
      (univ.filter fun a => j<tier b c (h a)).card  ≤  recent b c g T.card :=
    le_trans (card_le_card (show (univ.filter fun a => j<tier b c (h a)) ⊆ univ.filter (fun a => 1<tier b c (h a)) from fun a ha => mem_filter.mpr ⟨mem_univ _,lt_of_le_of_lt l (mem_filter.mp ha).2⟩)) q.all
  have x := fit 4 (by decide)
  have y := fit 2 (by decide)
  unfold mid high
  omega
#print axioms Change.count
end Forest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

