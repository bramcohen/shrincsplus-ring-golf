import Alias29ColumnRaw
namespace Short2755.Primary.RootGame.Alias29.Column
open Finset ShrincsGolfCandidate.CodeW
open _root_.Alias29.Shortage (Ans card_ans)
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
local instance : NeZero cols := ⟨by decide +kernel⟩

abbrev Root := Fin (2^128 / 5)
def reduce (x : Ans) : Root := ⟨x.toNat % (2^128 / 5),Nat.mod_lt _ (by decide)⟩
theorem rootBound (y : Root) :
    ((pre reduce y).card:ℚ) / Fintype.card Ans ≤ rho / Fintype.card Root := by
  have h : (pre reduce y).card ≤ #(range (2^256/(2^128 / 5)+1)) := by
    refine card_le_card_of_injOn (fun x => x.toNat / (2^128 / 5))
      (fun x _ => ?_) fun v hv w hw e => ?_
    · have := x.isLt
      apply mem_range.mpr
      dsimp only
      omega
    · have z := congrArg Fin.val ((mem_filter.mp hv).2.trans (mem_filter.mp hw).2.symm)
      simp only [reduce] at z
      dsimp only at e
      apply BitVec.eq_of_toNat_eq
      omega
  rw [card_range] at h
  rw [card_ans,Fintype.card_fin]
  exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by positivity)).trans (by decide +kernel)

variable {J : Type} (p : Policy J)
theorem decoded (z : Table J) (i : J) (y : Fin Alt131.radix) (h : p.choose (view z) = some (i,y))
    (k : Fin cols) (x : Ans) :
    let row := rotate (k - (z i).2) z
    let v := number (row i)
    let s := residue y.val k.val
    let key := s.val + 5*(reduce x).val
    p.choose (view row) = some (i,y) ∧ v/524288 = k.val ∧ key < 2^128 ∧
    Alt131.checkedJoin key y.val (k.val/5) = some v ∧
    Alt131.residue v y.val + 5*(reduce x).val = key := by
  let row := rotate (k - (z i).2) z
  have t : p.choose (view row) = some (i,y) := by rw [show view row = view z from stable _ _,h]
  have a := p.matched _ _ _ t
  have e : (row i).2 = k := by
    change (z i).2 + (k-(z i).2) = k
    exact add_sub_cancel _ _
  obtain ⟨b,c,d⟩ := components (row i)
  rw [e] at d
  have l := c.trans a
  have r : Alt131.residue (number (row i)) y.val = (residue y.val k.val).val := by
    unfold Alt131.residue residue
    rw [d]
  refine ⟨t,d,?_,?_,congrArg (· + 5*(reduce x).val) r⟩
  · have := (reduce x).isLt
    have := (residue y.val k.val).isLt
    omega
  · apply (_root_.Alias29.Wire.top_exact _ _ _ _).mpr
    exact ⟨b,l,congrArg (·/5) d,by rw [r];omega⟩

open Alt131.Wire
theorem packed {f : Fields} (hf : _root_.Alias29.Wire.Good f)
    (z : Table J) (i : J) (y : Fin Alt131.radix) (h : p.choose (view z) = some (i,y))
    (k : Fin cols) (x : Ans) :
    let row := rotate (k - (z i).2) z
    let v := number (row i)
    let key := (residue y.val k.val).val + 5*(reduce x).val
    let recd := insertTop f v
    (pack recd).length = 2755 ∧ unpack (pack recd) = some recd ∧
    readTop (pack recd) key y.val (k.val/5%Alt131.T_MSG) = some v := by
  obtain ⟨t,d,_,_,e⟩ := decoded p z i y h k x
  let row := rotate (k - (z i).2) z
  have b := components (row i)
  have g := _root_.Alias29.Wire.top_forward hf x.toNat b.1 y.isLt (b.2.1.trans (p.matched _ _ _ t))
  dsimp only at g ⊢
  change number (row i) / 524288 = k.val at d
  change Alt131.residue (number (row i)) y.val + 5*(x.toNat % (2^128/5)) = _ at e
  rw [d,e] at g
  exact g

#print axioms packed
#print axioms rootBound
#print axioms decoded
end
end Short2755.Primary.RootGame.Alias29.Column
