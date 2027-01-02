import SignPackValue
import Wire2752Sig

/-! Relate each entry triple to the bound on its typed wire field. -/
namespace Alias29.U2752.Signer.PackValue
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Wire (fields Sig2752)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3500000
set_option exponentiation.threshold 25000

def inputs (m : Memory) : List Nat :=
  (List.range 180).map fun i => (triple m i).toNat

variable {s t : MachineState} {m : Memory} {k : Fin 4} {sig : Sig2752 k} {i : Nat}

theorem inputs_length (m : Memory) : (inputs m).length = 180 := by simp [inputs]

theorem inputs_get (m : Memory) (hi : i < 180) :
    (inputs m).getD i 0 = (triple m i).toNat := by
  rw [inputs,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range hi]
  rfl

private def fitsField (x : Nat) (f : Nat × Nat) := x < 2^f.1 * f.2

private theorem combine {a b : List Nat} {u v : List (Nat × Nat)}
    (h : List.Forall₂ fitsField a u) (q : List.Forall₂ fitsField b v) :
    List.Forall₂ fitsField (a++b) (u++v) := by
  induction h with
  | nil => exact q
  | cons xy _ ih => exact .cons xy ih

private theorem block {n : Nat} (x : Fin n → Nat) (f : Fin n → Nat × Nat)
    (ok : ∀ j, fitsField (x j) (f j)) :
    List.Forall₂ fitsField (List.ofFn x) (List.ofFn f) := by
  induction n with
  | zero => exact .nil
  | succ n ih =>
    rw [List.ofFn_succ,List.ofFn_succ]
    exact .cons (ok 0) (ih _ _ (fun j => ok j.succ))

private theorem valid (s : Sig2752 k) : List.Forall₂ fitsField (fields s) (Wire.layout k) := by
  have nonce (i : Fin 4) : fitsField (s.leafNonce i).val (0,Wire.leafNonceR i) := by
    simp [fitsField]
  unfold fields Wire.layout
  exact .cons s.salt.isLt (.cons s.guard.isLt (combine (block _ _ (fun i => (s.marks i).isLt))
    (.cons s.lastTip.isLt (combine (block _ _ nonce)
      (.cons s.ringNonce.isLt (.cons s.top.isLt (combine (block _ _ (fun i => (s.leaf i).isLt))
        (block _ _ (fun i => (s.path i).isLt)))))))))

private theorem atIndex {a : List Nat} {u : List (Nat × Nat)}
    (h : List.Forall₂ fitsField a u) (hi : i < a.length) :
    fitsField (a.getD i 0) (u.getD i (0,0)) := by
  induction h generalizing i with
  | nil => cases hi
  | cons xy _ ih =>
    cases i with
    | zero => exact xy
    | succ i => exact ih (Nat.lt_of_succ_lt_succ hi)

/-- All 180 source values fit the width and radix read by the machine. -/
theorem fields_valid (eq : inputs m = fields sig) (i : Nat) (hi : i < 180) :
    (triple m i).toNat < 2^((Wire.layout k).getD i (0,0)).1 * ((Wire.layout k).getD i (0,0)).2 := by
  rw [← inputs_get m hi, eq]
  exact atIndex (valid sig) (by rw [Wire.fields_length]; exact hi)

end Alias29.U2752.Signer.PackValue
