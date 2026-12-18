import TrioJointEvent
namespace Short2755.Primary.Trio.Joint
open Finset ShrincsGolfCandidate.CodeW
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open RootPrice Rank
open _root_.Short2755.Primary.Grid.Join.Measure
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000

def finish (s : ℕ) : List Mark → ℕ
  | [] => s
  | t::ts => finish t.after ts

theorem residue (x rest s : ℕ) (l : List Mark) (m : marked rest x l)
    (init : l = [] → x/size rest l % 2049 = s) :
    x/rest%2049 = finish s l := by
  induction l generalizing s with
  | nil => exact init rfl
  | cons t ts ih =>
    rw [marked] at m
    exact ih t.after m.2.2 (fun _ => next m.1 m.2.1)

def terminal (v : Path) (y b : ℕ) :=
  aligned y (pos 16 (tag v 0) 13 2) ∧ Whole2049.bit (tag v 0) (code 16 13) 2 = b

theorem readTerminal (v : Path) (y b : ℕ) (h : terminal v y b) :
    aligned y ((wire v).val/2%2049) ∧ (wire v).val%2=b := by
  unfold terminal at h
  rw [actual v _ _ (by decide) (by decide),wireBit v (by decide) (by decide)] at h
  have e : offset 13 + 2 + 1 = 44 := by
    have a := endOffset
    rw [show 14 = 13+1 from rfl,nextOffset] at a
    change offset 13 + 3 = 44 at a
    omega
  rw [e,show offset 13 + 2 = 43 by omega] at h
  simp only [read,show 44-43=1 from rfl,pow_one,Nat.sub_self,pow_zero,Nat.div_one] at h
  exact h

theorem groupedMember (p : Pattern) (v : Path) (L y b : ℕ) (hl : p.rest = 2*L)
    (init : p.marks = [] → p.same = true) (m : realizes v p) (t : terminal v y b) :
    wire v ∈ (finalBit p L (finish p.start p.marks) y b hl).paths := by
  have ok := toWire m
  have r := residue (wire v).val p.rest p.start p.marks ok.2 (by
    intro h
    have a := ok.1
    rw [if_pos (init h)] at a
    rw [p.width,a,Nat.mod_eq_of_lt (show p.start.val < 2049 by omega)])
  change wire v ∈ projected p _ _ _
  rw [projected,mem_filter]
  exact ⟨physical m,r,readTerminal _ _ _ t⟩

theorem grouped (p : Pattern) (L y b : ℕ) (hl : p.rest = 2*L)
    (init : p.marks = [] → p.same = true) :
    umean Path (fun v => if realizes v p ∧ terminal v y b then 1 else 0) ≤
      mass p * ((area (finish p.start p.marks*L) L y).card / (2*(L:ℚ))) := by
  apply le_trans _ (single (finalBit p L (finish p.start p.marks) y b hl))
  apply umean_mono
  intro v
  split
  · rename_i h
    rw [ind,if_pos (groupedMember p v L y b hl init h.1 h.2)]
  · exact indNN _ _

theorem different (p : Pattern) (y b : ℕ) (hy : y < 2049) :
    umean Path (fun v => if realizes v p ∧ terminal v y b then 1 else 0) ≤
      15/16 * (8/3840) := by
  apply le_trans _ ((single (unmarked y b)).trans
    (mul_le_mul_of_nonneg_left (projectOther 0 y hy) (by norm_num)))
  apply umean_mono
  intro v
  split
  · rename_i h
    have a : wire v ∈ (unmarked y b).paths := mem_filter.mpr ⟨mem_univ _,readTerminal _ _ _ h.2⟩
    rw [ind,if_pos a]
  · exact indNN _ _

#print axioms grouped
#print axioms different
end
end Short2755.Primary.Trio.Joint
