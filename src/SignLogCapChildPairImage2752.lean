import SignLogCapChildPairBytes2752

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

open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.U2752.Signer (image layout_ok size_lt_limit data_length base_eq)

private def block (x : Nat) : List (BitVec 8) :=
  List.ofFn fun i : Fin 256 => BitVec.ofNat 8 (x >>> (8*i.val))

private theorem skip (n : Nat) (xs : List Nat) :
    (xs.flatMap block).drop (n*256) = (xs.drop n).flatMap block := by
  induction n generalizing xs with
  | zero => simp
  | succ n ih =>
    cases xs with
    | nil => simp
    | cons x xs =>
      have len : (block x).length = 256 := List.length_ofFn
      have first : ((block x) ++ xs.flatMap block).drop 256 = xs.flatMap block := by
        rw [← len,List.drop_left]
      rw [List.flatMap_cons,Nat.succ_mul,Nat.add_comm,← List.drop_drop,first,ih,List.drop_succ_cons]

set_option maxRecDepth 25000 in
set_option maxHeartbeats 2200000 in
theorem tableBytes :
    (image.data.drop (84*256)).take 1232 = (encode (pairs 25)).take 1232 := by
  refine (congrArg (List.take 1232) (skip 84 _)).trans ?_
  apply eq_of_beq
  decide +kernel

theorem initialCoord (input : ShrincsGolf.Input legacy2752.sizes .sign)
    (hn : n < 616) (hi : i < 2) :
    selectByte (initialState legacy2752 .sign input) n i = coord n i := by
  have pos : 84*256+(2*n+i) < image.data.length := by rw [data_length]; omega
  have rd : (initialState legacy2752 .sign input).getByte
      (BitVec.ofNat 64 (dataBase image + (84*256+(2*n+i)))) = image.data[84*256+(2*n+i)] :=
    initialState_sign_getByte_data legacy2752 input layout_ok size_lt_limit _ pos
  rw [base_eq,← Nat.add_assoc] at rd
  have eq := congrArg (fun xs => xs[2*n+i]?) tableBytes
  rw [List.getElem?_take_of_lt (by omega),List.getElem?_take_of_lt (by omega),
    List.getElem?_drop,List.getElem?_eq_getElem pos,positions hn hi,Option.some.injEq] at eq
  have small : coord n i < 256 := by
    have := livePair (m := 25) le_rfl (by omega : n < 25*25)
    unfold coord
    split <;> omega
  unfold selectByte
  rw [Nat.add_assoc 0xffb400]
  change ((initialState legacy2752 .sign input).getByte
    (BitVec.ofNat 64 (0xff6000+84*256+(2*n+i)))).toNat = _
  rw [rd,eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small]

end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.PairOrder
end
