import Alias29ColumnRaw
namespace Short2755.Primary.RootGame.Alias29.Column
open Finset ShrincsGolfCandidate.CodeW
noncomputable section
set_option exponentiation.threshold 10000
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
section
open _root_.Alias29.Shortage (Ans card_ans)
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

open _root_.Alias29.Shortage (Ans)
open scoped Classical
variable {J : Type} [Fintype J] (p : Policy J)
variable (f : (J → Ans) → Ans → ℚ)
def realPay := umean (J → Ans) (fun x =>
  match p.choose (view (map decode x)) with
  | none => 0
  | some _ => umean Ans (f x))
def rootCost (x : J → Ans) := umean Root (cost reduce (f x))
def score : Table J → ℚ := cost (map decode) (rootCost f)
def projected (z : Table J) := cell p (score f) z

variable (hf : ∀ x y, 0 ≤ f x y)
include hf in
theorem rootNN (x : J → Ans) : 0 ≤ rootCost f x :=
  umean_nonneg (positive _ _ (hf x))
include hf in
theorem projNN (z : Table J) (u : ℕ) (s : Fin 5) : 0 ≤ projected p f z u s := by
  unfold projected cell
  split
  · exact le_rfl
  · dsimp only
    split
    · exact positive _ _ (rootNN f hf) _
    · exact le_rfl

def stage (x : J → Ans) :=
  match p.choose (view (map decode x)) with
  | none => 0
  | some _ => rootCost f x

theorem stageEq (z : Table J) : cost (map decode) (stage p f) z = paid p (score f) z := by
  have e (x) (hx : x ∈ pre (map decode) z) : stage p f x =
      match p.choose (view z) with
      | none => 0
      | some _ => rootCost f x := by
    unfold stage
    rw [(mem_filter.mp hx).2]
  unfold cost paid
  rw [sum_congr rfl e]
  cases p.choose (view z) <;> simp only [sum_const_zero,zero_div] <;> rfl

include hf in
theorem rawTransfer :
    realPay p f ≤ rate^Fintype.card J * rho *
      umean (Table J) (fun z => RootGame.uniform (right p z) (projected p f z)) := by
  have nn (x) : 0 ≤ stage p f x := by
    unfold stage
    split
    · exact le_rfl
    · exact rootNN f hf _
  have r := transferMany decode (stage p f) nn rate maxRatio
  rw [funext (stageEq p f),orbit] at r
  have e : realPay p f ≤ rho * umean (J → Ans) (stage p f) := by
    rw [←umean_mul_left]
    apply umean_mono
    intro x
    unfold stage
    split
    · rw [mul_zero]
    · exact transfer reduce (f x) (hf x) rho rootBound
  rw [mul_comm _ rho,mul_assoc]
  exact e.trans (mul_le_mul_of_nonneg_left r (by decide +kernel : 0 ≤ rho))

#print axioms rawTransfer
end
end Short2755.Primary.RootGame.Alias29.Column
