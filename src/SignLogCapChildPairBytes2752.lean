import SignLogCapChildPairOrder2752

/-! See docs/reduction/SignLogCapChildTipSelectors2752.md. -/
noncomputable section
namespace Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.PairOrder
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open ShrincsGolfCandidate.Match (disc newp)
open Alias29.Shortage (Ans)

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000

variable {V : Type} {i j m n d : Nat}

def encode (ps : List (Nat × Nat)) :=
  ps.flatMap fun p => [BitVec.ofNat 8 p.1,BitVec.ofNat 8 p.2]

theorem encodeLength (ps : List (Nat × Nat)) : (encode ps).length = 2*ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change (BitVec.ofNat 8 p.1 :: BitVec.ofNat 8 p.2 :: encode ps).length = _
    simp only [List.length_cons]
    omega

theorem encodeAt (ps : List (Nat × Nat)) (hn : n < ps.length) (hi : i < 2) :
    (encode ps)[2*n+i]? = some (BitVec.ofNat 8 (if i = 0 then ps[n].1 else ps[n].2)) := by
  induction ps generalizing n with
  | nil => simp at hn
  | cons p ps ih =>
    cases n with
    | zero => interval_cases i <;> rfl
    | succ n =>
      change (BitVec.ofNat 8 p.1 :: BitVec.ofNat 8 p.2 :: encode ps)[2*(n+1)+i]? = _
      rw [show 2*(n+1)+i = (2*n+i+1)+1 by omega,List.getElem?_cons_succ,
        List.getElem?_cons_succ,List.getElem_cons_succ]
      exact ih (by simp at hn; exact hn)

def coord (n b : Nat) := if b = 0 then (atPair n).1 else (atPair n).2

theorem positions (hn : n < 616) (hi : i < 2) :
    (encode (pairs 25))[2*n+i]? = some (BitVec.ofNat 8 (coord n i)) := by
  have live : n < (pairs 25).length := by rw [size]; omega
  rw [encodeAt _ live hi,readPair le_rfl live,coord]

end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.PairOrder
end
