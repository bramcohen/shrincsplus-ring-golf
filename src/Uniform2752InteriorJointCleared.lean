import Uniform2752InteriorBandMatrix

/-! JointCleared2752. -/
namespace Uniform2752InteriorBandMatrix.Exact
set_option autoImplicit false
def effective (f : Nat) (cost : List Nat) :=
  if f = 0 then cost else clearBit f 16 cost
def off (f i : Nat) := i - (i &&& f)

private theorem clearMap (f k : Nat) (g : Nat → Nat) (l : List Nat) :
    clearBit f k (l.map g) = (clearBit f k l).map g := by
  induction k generalizing l with
  | zero => rfl
  | succ k ih =>
    cases l with
    | nil => rfl
    | cons x xs =>
      rw [show (x :: xs).map g = g x :: xs.map g from rfl,clearBit,clearBit]
      rw [← List.map_cons]
      simp only [List.map_append,← List.map_take,← List.map_drop,ih]

theorem cleared (f : Nat) (cost : List Nat)
    (hf : f ∈ [0,1,2,4,8]) (hc : cost.length = 16) :
    effective f cost = (List.range 16).map fun i => cost.getD (off f i) 0 := by
  have addr : effective f (List.range 16) = (List.range 16).map (off f) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  let g := fun i => cost.getD i 0
  have e : cost = (List.range 16).map g := by
    apply List.ext_getElem (by simp [hc])
    intro i hi hj
    simp [g,List.getD,List.getElem?_eq_getElem hi]
  have comm : effective f ((List.range 16).map g) = (effective f (List.range 16)).map g := by
    unfold effective
    split
    · rfl
    · exact clearMap ..
  rw [← e,addr,List.map_map] at comm
  exact comm

theorem clearAt (f : Nat) (cost : List Nat) (i : Nat)
    (hf : f ∈ [0,1,2,4,8]) (hc : cost.length = 16) (hi : i < 16) :
    (effective f cost).getD i 0 = cost.getD (off f i) 0 := by
  have lt : i < (List.range 16).length := by simpa
  rw [cleared f cost hf hc]
  simp [List.getD,List.getElem?_eq_getElem lt]

theorem requiredLt (M : MatIn) : required M < 16 := by
  unfold required
  split
  · have h : M.rel.toNat ≤ 3 := by omega
    exact Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) h) (by decide)
  · decide
#print axioms clearAt
#print axioms requiredLt

private theorem productLen (cost : Nat) (l v : List Nat) :
    (l.foldl (fun z k => z.map (· * cost) ++ z.map (· * k)) v).length = v.length * 2^l.length := by
  induction l generalizing v with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons,ih,List.length_append,List.length_map,List.length_cons,Nat.pow_succ']
    rw [← Nat.mul_two, Nat.mul_assoc]

theorem masksLen (K : Consts) (M : MatIn) (c h : Nat) : (masks K M c h).length = 16 := by
  unfold masks products
  split <;> simp [productLen]
#print axioms cleared
#print axioms masksLen
end Uniform2752InteriorBandMatrix.Exact
