import RetainCommon2752

namespace RetainPacked2752
open RetainBatch2752
set_option autoImplicit false

def seventh (q : Nat) (P : State → Nat) : Batch Output :=
  concat (fun k => concat (fun x => concat (fun y => concat (fun z =>
    concat (fun a => concat (fun b => concat (fun c =>
      let w : State := ⟨k,x,y,z,a,b,c⟩
      single (false,w) (P w)) (min z 1+1)) (min y 1+1)) (min x 1+1))
      (q-k-x-y+1)) (q-k-x+1)) (q-k+1)) (q+1)

def unseen (F : Price) : Price := fun i _ w => F i false w

theorem seventh_eq (s : Config) (F : Price) :
    value (priceAt (unseen F)) (seventh s.q (mass s 6)) = initial s F := by
  simp only [seventh, concat_eq, single_eq, initial]
  <;> rfl

end RetainPacked2752
