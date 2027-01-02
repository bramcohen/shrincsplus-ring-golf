import Uniform2752NonceMachineFill
import SignLogImage2752
import SignInitialData

/-! Check the square rank bytes read by the submitted signer after initialization. See NonceCount2752.md. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
set_option exponentiation.threshold 5000


open ShrincsGolf _root_.Alias29.U2754.Images
open Uniform2752.Reader.PM
open Uniform2754.Calls.Wire (Ring)
open Short2755.Primary.RootGame.FitsCert (P)
attribute [local irreducible] Bank.book
open Uniform2754.Calls.Wire (Label widen unary half)
open Physical (packed owners owner_cases)
open MenuRisk (Width)

open ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open _root_.Alias29.U2752.SignerLog (sub image data_length base_eq layout_ok size_lt_limit)

namespace SquareTable
def block (x : Nat) : List (BitVec 8) :=
  List.ofFn fun i : Fin 256 => BitVec.ofNat 8 (x >>> (8*i.val))

theorem skip (n : Nat) (xs : List Nat) :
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

def check (xs : List (BitVec 8)) : Prop :=
  ∀ i : Fin 25, ∀ b : Bool,
    (xs[2*i.val+b.toNat]?).map BitVec.toNat = some (Width.coord i.val b)

set_option maxRecDepth 26000 in
theorem checked : check (image.data.drop (84*256)) := by
  rw [show image.data.drop (84*256) = _ from skip 84 _]
  unfold check
  decide +kernel

theorem initial (input : ShrincsGolf.Input sub.sizes .sign) (i : Fin 25) (b : Bool) :
    _root_.Alias29.U2752.Signer.MenuMiss.nonce (initialState sub .sign input) i.val b.toNat = Width.coord i.val b := by
  let j := 2*i.val + b.toNat
  have hj : j < 50 := by unfold j; cases b <;> simp <;> omega
  have pos : 84*256+j < image.data.length := by rw [data_length]; omega
  have rd : (initialState sub .sign input).getByte
      (BitVec.ofNat 64 (dataBase image + (84*256+j))) = image.data[84*256+j] :=
    initialState_sign_getByte_data sub input layout_ok size_lt_limit _ pos
  rw [base_eq,← Nat.add_assoc] at rd
  have atByte : j < (image.data.drop (84*256)).length := by rw [List.length_drop]; omega
  have hit := checked i b
  rw [List.getElem?_eq_getElem atByte,List.getElem_drop,Option.map_some] at hit
  unfold _root_.Alias29.U2752.Signer.MenuMiss.nonce _root_.Alias29.U2752.Signer.MenuMiss.table
  rw [_root_.Alias29.U2752.Signer.MenuMiss.add,Nat.add_assoc]
  change ((initialState sub .sign input).getByte
    (BitVec.ofNat 64 (0xff6000 + 84*256 + j))).toNat = _
  rw [rd]
  exact Option.some.inj hit

def Correct (s : MachineState) :=
  ∀ i : Fin 25, ∀ b : Bool, _root_.Alias29.U2752.Signer.MenuMiss.nonce s i.val b.toNat = Width.coord i.val b

theorem preserve {s t : MachineState} (ok : Correct s)
    (eq : ∀ a : Limb, 0xffb400 ≤ a.toNat → a.toNat < 0xffb438 → t.getMem a = s.getMem a) :
    Correct t := by
  intro i b
  rw [← ok i b,_root_.Alias29.U2752.Signer.MenuMiss.nonce,_root_.Alias29.U2752.Signer.MenuMiss.nonce,MachineState.getByte,MachineState.getByte,eq]
  all_goals
    rw [_root_.Alias29.U2752.Signer.MenuMiss.table,_root_.Alias29.U2752.Signer.MenuMiss.add,alignToDword_toNat,_root_.Alias29.U2752.Signer.MenuMiss.w,BitVec.toNat_ofNat]
    cases b <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega

#print axioms skip
#print axioms checked
#print axioms initial
#print axioms preserve
end SquareTable
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
