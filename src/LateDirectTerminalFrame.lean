import LateDirectBillRun

namespace Uniform2754.LateProduct.Fast.Bank.Run

private def terminalTicks (n bill : Nat) : Nat :=
  upward (bill + 12) (unit n)

theorem charge_terminal_eq (u n bill raw : Nat) :
    charge u 10 n bill raw = unit n * terminalTicks n bill := by
  simp [charge, roundUp, terminalTicks]

/-- Round a positive number of price units up to the frame's integer grid. -/
private def terminalCode (value : Nat) : Nat :=
  if value < 4096 then value else
    let shift := value.log2 - 11
    let mantissa := upward value (2 ^ shift)
    if mantissa = 4096 then (shift + 2) * 2048
    else (shift + 1) * 2048 + (mantissa - 2048)

private def terminalMissing (n a : Nat) (w : State) (i : Bool) : Bool :=
  decide (a = 2 ∨
    (a = 1 ∧ w.z = 4 ∧
      ((n = 7 ∧ w.k = 0 ∧ w.x = 3 ∧ i = false) ∨
        (w.k + w.x + w.z < n ∧
          ((w.k = 0 ∧ w.x = 3) ∨ (4 ≤ w.k + w.x ∧ w.k + w.x ≤ 5))))) ∨
    (a = 3 ∧ w.k = 0 ∧ w.x = 1 ∧ w.tx = 2 ∧
      w.ty = (if w.y = 0 then 0 else 2) ∧ w.tz = (if w.z = 0 then 0 else 2) ∧
      ((w.y + w.z = 4 ∧ 11 ≤ n) ∨ (w.y + w.z = 5 ∧ 14 ≤ n))))

/-- Compute the terminal frame from its installed charges and group directory. -/
def terminalFrame (header : Nat) (K : Directory) (M : Map) (n : Nat) (A : Charges) : Frame :=
  let bill := A.book K M 10 n
  let fine := fun g r i =>
    let j := (header >>> (36*g)) &&& 4095
    let (a, w) := K.row n (j+r)
    if terminalMissing n a w i then 0 else terminalCode (terminalTicks n (bill.fine i a w))
  Frame.computed header fine (fun k i => terminalCode (terminalTicks n (bill.pool i k)))

#print axioms charge_terminal_eq

end Uniform2754.LateProduct.Fast.Bank.Run
