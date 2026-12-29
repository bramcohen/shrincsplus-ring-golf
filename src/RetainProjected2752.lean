import RetainSelected2752

namespace RetainPacked2752.Projected
open RetainBatch2752 Alias29 Alias29.PairLite
set_option autoImplicit false

abbrev Point := Nat × Nat × Nat × Nat
abbrev Charge := Nat → Nat → Nat → Nat → Int

def signed (F : Charge) : Batch Point → Int
  | [] => 0
  | ((x,y,z,w),r) :: tail => (r:Int) * F x y z w + signed F tail

theorem append_signed (F : Charge) (xs ys : Batch Point) :
    signed F (xs ++ ys) = signed F xs + signed F ys := by
  induction xs with
  | nil => simp [signed]
  | cons a _ ih =>
    rcases a with ⟨⟨x,y,z,w⟩,r⟩
    simp only [List.cons_append, signed, ih, Int.add_assoc]

theorem concat_signed (F : Charge) (f : Nat → Batch Point) (n : Nat) :
    signed F (concat f n) = FastRows.total (fun j => signed F (f j)) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [concat, append_signed, ih, FastRows.total]

def point (b x y z w : Nat) : Batch Point :=
  let r := FastEnd.fastMass b x y z w
  if r = 0 then [] else [((x,y,z,w),r)]

def slab (b x : Nat) :=
  concat (fun y => concat (fun z => concat (point b x y z) 10) 10) 10

theorem point_eq (F : Charge) (b x y z w : Nat) :
    signed F (point b x y z w) =
      let c := FastEnd.fastMass b x y z w
      if c = 0 then 0 else (c:Int) * F x y z w := by
  simp only [point]
  split <;> simp [signed]

theorem total_eq (b : Nat) (F : Charge) :
    signed F (concat (slab b) 10) = totalCost b F := by
  simp only [slab, concat_signed, point_eq, totalCost]

end RetainPacked2752.Projected
