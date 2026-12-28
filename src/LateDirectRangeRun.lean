import LateDirectWire

namespace Uniform2754.LateProduct.Fast.Bank.Run

def frameInterval (D : Frame) (K : Directory) (P : Prices) (u b n C : Nat) (I X : Values)
    (a z : Nat) :=
  every (fun g =>
    let x := D.field g 2
    let start := a-x
    let finish := min (D.field g 1) (z-x)
    every (fun t => check D K P u b n C I X g (start+t)) (finish-start)) 29

def Tape.range (T : Tape) (P : Prices) (u b n a z : Nat) :=
  frameInterval (T.slots b) T.directory P (shared u b) b n (T.bound u n (b+1))
    (T.bill b) (T.short P u n (b+1)) a z

def Tape.pooled (T : Tape) (P : Prices) (u b n : Nat) :=
  pools (T.slots b) P (shared u b) b n (T.bound u n (b+1))
    (T.bill b) (T.short P u n (b+1))

end Uniform2754.LateProduct.Fast.Bank.Run
