import Uniform2754PairedLowSelect
set_option autoImplicit false

/- Retained points of the layer of Run10B2, as a mask per column (bit k set: the digit f = 0 at k of the table column is nonzero).
This is all the information of the table that the layer needs once the cached values are dropped. -/
namespace Alias29.PairLite.Tape.P1.Free
def keepMask2 (x y z : Nat) : Nat :=
  match x,y,z with
  | 0,0,0 => 62
  | 0,1,0 => 62
  | 0,4,0 => 30
  | 0,6,0 => 30
  | 0,8,0 => 30
  | 1,0,0 => 31
  | 1,1,0 => 31
  | 1,4,0 => 31
  | 1,6,0 => 15
  | 1,8,0 => 15
  | 2,0,0 => 30
  | 2,1,0 => 30
  | 2,4,0 => 14
  | 2,6,0 => 14
  | 2,8,0 => 6
  | 3,0,0 => 28
  | 3,1,0 => 28
  | 3,4,0 => 28
  | 3,6,0 => 12
  | 3,8,0 => 12
  | 4,0,0 => 31
  | 4,1,0 => 15
  | 4,4,0 => 15
  | 4,6,0 => 15
  | 4,8,0 => 7
  | 5,0,0 => 14
  | 5,1,0 => 14
  | 5,4,0 => 14
  | 5,6,0 => 14
  | 5,8,0 => 6
  | 6,0,0 => 15
  | 6,1,0 => 15
  | 6,4,0 => 7
  | 6,6,0 => 7
  | 6,8,0 => 3
  | 7,0,0 => 15
  | 7,1,0 => 15
  | 7,4,0 => 7
  | 7,6,0 => 7
  | 7,8,0 => 3
  | 8,0,0 => 7
  | 8,1,0 => 7
  | 8,4,0 => 7
  | 8,6,0 => 3
  | _,_,_ => 0
def keep2 : PickRow := fun k x y z => decide ((keepMask2 x y z >>> k) % 2 = 1)
end Alias29.PairLite.Tape.P1.Free
