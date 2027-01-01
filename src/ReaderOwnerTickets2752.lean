import SignMenuDigits2752
import Uniform2754CallsOwner

/-! R3oOwner2752 §3. Read the exact discovery indices from the owner ROM. -/
namespace Alias29.U2752.Signer.Scan.Stores.Menu.Rom
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2754.Calls (Width halves)
open Uniform2754.Calls.Wire (rootCount rootQueue rootTickets queue tickets queue_length rootLength)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2300000

def byte (s : MachineState) (j : ℕ) := (s.getByte (MenuMiss.w (0xffb400+j))).toNat

def Reads {n : ℕ} (s : MachineState) (j : ℕ) (pair : Fin n × Fin n) :=
  byte s (2*j) = pair.1.val ∧ byte s (2*j+1) = pair.2.val

def flatten {n : ℕ} (xs : List (Fin n × Fin n)) : List ℕ :=
  xs.flatMap fun p => [p.1.val,p.2.val]

theorem flatten_at {n j : ℕ} {p : Fin n × Fin n} {xs : List (Fin n × Fin n)}
    (eq : xs[j]? = some p) :
    (flatten xs)[2*j]? = some p.1.val ∧ (flatten xs)[2*j+1]? = some p.2.val := by
  induction j generalizing xs with
  | zero =>
    cases xs with
    | nil => simp at eq
    | cons x xs =>
      have same : x = p := Option.some.inj eq
      subst x
      exact ⟨rfl,rfl⟩
  | succ j ih =>
    cases xs with
    | nil => simp at eq
    | cons x xs =>
      rw [Nat.mul_succ]
      exact ih (xs := xs) eq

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

def window (k : ℕ) (xs : List (BitVec 8)) := (xs.take (2*k)).map BitVec.toNat

theorem root_window (w : Width) :
    window (rootCount w) (image.data.drop (84*256)) =
      flatten ((rootQueue w).take (rootCount w)) := by
  refine (congrArg (window (rootCount w)) (skip 84 _)).trans ?_
  cases w <;> decide +kernel

theorem half_window :
    window 25 (image.data.drop (84*256)) = flatten queue := by
  refine (congrArg (window 25) (skip 84 _)).trans ?_
  decide +kernel

variable {input : ShrincsGolf.Input legacy2752.sizes .sign} {t : MachineState}

theorem byte_read (high : High (initialState legacy2752 .sign input) t)
    {k j : ℕ} (hk : k ≤ 616) (hj : j < 2*k) :
    (window k (image.data.drop (84*256)))[j]? = some (byte t j) := by
  have pos : 84*256+j < image.data.length := by rw [data_length]; omega
  have rd : (initialState legacy2752 .sign input).getByte
      (BitVec.ofNat 64 (dataBase image + (84*256+j))) = image.data[84*256+j] :=
    initialState_sign_getByte_data legacy2752 input layout_ok size_lt_limit _ pos
  rw [base_eq,← Nat.add_assoc] at rd
  have same : t.getByte (MenuMiss.w (0xffb400+j)) =
      (initialState legacy2752 .sign input).getByte (MenuMiss.w (0xffb400+j)) := by
    rw [MachineState.getByte,high _ ?_]
    · rfl
    rw [alignToDword_toNat,MenuMiss.w,bv_ofNat_toNat_of_lt (by omega)]
    omega
  rw [window,List.getElem?_map,List.getElem?_take,if_pos hj,List.getElem?_drop,
    List.getElem?_eq_getElem pos,byte,same]
  exact congrArg (fun x : BitVec 8 => some x.toNat) rd.symm

theorem reads_of_window (high : High (initialState legacy2752 .sign input) t)
    {n k j : ℕ} {p : Fin n × Fin n} {xs : List (Fin n × Fin n)}
    (hk : k ≤ 616) (hj : j < k)
    (table : window k (image.data.drop (84*256)) = flatten xs) (atPair : xs[j]? = some p) :
    Reads t j p := by
  obtain ⟨l,r⟩ := flatten_at atPair
  rw [← table,byte_read high (j := 2*j) hk (by omega)] at l
  rw [← table,byte_read high (j := 2*j+1) hk (by omega)] at r
  exact ⟨Option.some.inj l,Option.some.inj r⟩

theorem root_read (high : High (initialState legacy2752 .sign input) t)
    (w : Width) (j : Fin (rootCount w)) : Reads t j.val (rootTickets w j) := by
  refine reads_of_window high (by cases w <;> decide) j.isLt (root_window w) ?_
  rw [List.getElem?_take,if_pos j.isLt,List.getElem?_eq_getElem (j.isLt.trans_le (rootLength w))]
  rfl

theorem half_read (high : High (initialState legacy2752 .sign input) t)
    (w : Width) (j : Fin (halves w)) : Reads t j.val (tickets w j) := by
  have bound : halves w ≤ 25 := by cases w <;> decide
  have hj := j.isLt.trans_le bound
  refine reads_of_window high (by decide) hj half_window ?_
  rw [List.getElem?_eq_getElem (show j.val < queue.length by rw [queue_length]; exact hj)]
  rfl

#print axioms flatten_at
#print axioms skip
#print axioms root_window
#print axioms half_window
#print axioms byte_read
#print axioms reads_of_window
#print axioms root_read
#print axioms half_read
end Alias29.U2752.Signer.Scan.Stores.Menu.Rom
