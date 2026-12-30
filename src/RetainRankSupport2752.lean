import RetainRankPrune2752
import Alias29PinAllCoreEq

namespace Short2755.Primary.RootGame.Alias29.Reentry.RankSupport2752
open Paths Contacts Paired Finset _root_.Alias29.CDF
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000

theorem sameSum (b : ℕ) (z : Fin (radix b)) :
    vec b z 0 + vec b z 1 + vec b z 2 + vec b z 3 = Paths.sumAt b := by
  have h := (Paths.allowed b z).2.2.2.2
  simp only [vec, digitAt, Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod]
  exact h

theorem noSmaller (b : ℕ) (z : Fin (radix b)) :
    _root_.Alias29.FastRows.cnt b (vec b z 0) (vec b z 1) (vec b z 2) (vec b z 3) = 0 := by
  have hi (i : Fin 4) : vec b z i ≤ cap b+1 :=
    Nat.le.step (Paths.bounded b z _)
  rw [cntFast, cnt_eq b (vec b z) hi, exactCount b _ hi, admitted]
  by_contra hn
  obtain ⟨r,hr⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hn)
  have lt : ∀ i, vec b r i < vec b z i := (mem_filter.mp hr).2
  have h0 := lt 0
  have h1 := lt 1
  have h2 := lt 2
  have h3 := lt 3
  have := sameSum b r
  have := sameSum b z
  omega

theorem source (b : ℕ) (t : Projected)
    (pos : _root_.Alias29.FastEnd.fastMass b (t 0) (t 1) (t 2) (t 3) ≠ 0) :
    ∃ z : Fin (radix b), ∀ i, (t i).val = vec b z i ∨ (t i).val = cap b+1 := by
  have hi (i : Fin 4) : projVec t i ≤ 9 := Nat.le_of_lt_succ (t i).isLt
  rw [Partial.fastMass4] at pos
  change Paired.fastMass b (projVec t 0) (projVec t 1) (projVec t 2) (projVec t 3) ≠ 0 at pos
  rw [← projectMassEq b (projVec t) hi, projectionPrice] at pos
  obtain ⟨p,hp⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero pos)
  have he := (mem_filter.mp hp).2
  subst t
  refine ⟨p.1, ?_⟩
  intro i
  change (if p.2 i then vec b p.1 i else cap b+1) = vec b p.1 i ∨
    (if p.2 i then vec b p.1 i else cap b+1) = cap b+1
  split <;> simp

theorem supported (b x y z w : ℕ) (hx : x < 10) (hy : y < 10) (hz : z < 10) (hw : w < 10)
    (pos : _root_.Alias29.FastEnd.fastMass b x y z w ≠ 0) :
    x ≤ cap b+1 ∧ y ≤ cap b+1 ∧ z ≤ cap b+1 ∧ w ≤ cap b+1 ∧
      (x ≤ cap b → y ≤ cap b → z ≤ cap b → w ≤ cap b →
        _root_.Alias29.FastRows.cnt b x y z w = 0) := by
  let t : Projected := ![⟨x,hx⟩,⟨y,hy⟩,⟨z,hz⟩,⟨w,hw⟩]
  obtain ⟨a,ha⟩ := source b t pos
  have bx : x = vec b a 0 ∨ x = cap b + 1 := ha 0
  have by' : y = vec b a 1 ∨ y = cap b + 1 := ha 1
  have bz : z = vec b a 2 ∨ z = cap b + 1 := ha 2
  have bw : w = vec b a 3 ∨ w = cap b + 1 := ha 3
  have le (i : Fin 4) : vec b a i ≤ cap b := Paths.bounded b a _
  have h0 := le 0
  have h1 := le 1
  have h2 := le 2
  have h3 := le 3
  refine ⟨by omega,by omega,by omega,by omega,?_⟩
  intro lx ly lz lw
  rw [bx.resolve_right (by omega), by'.resolve_right (by omega), bz.resolve_right (by omega),
    bw.resolve_right (by omega)]
  exact noSmaller b a

end
end Short2755.Primary.RootGame.Alias29.Reentry.RankSupport2752

namespace RetainRankAxes2752
open Alias29.PairLite
open Short2755.Primary.RootGame.Alias29.Reentry.RankSupport2752
set_option autoImplicit false

theorem allBooks (b : Nat) : Law b := supported b

theorem exactRank (u b k : Nat) (n : Bool → Nat) (v : Bool) (R : Nat) (m d : Mask) :
    shortRank u b k n v R m d = calcSum u b k n v R m d :=
  shortRank_eq u b k n v R m d (allBooks b)

end RetainRankAxes2752
