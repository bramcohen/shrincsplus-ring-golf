import SignLogA5Reserve2752

/-! See SignLogA5Reserve2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height framePtr)
open Stores.Owner.Heap (Inventory PairedInventory Update bump beginAt endAt limitAt Drawn)
open Cache (Slot Paired addrOf)
open Signer.OwnerTip (w read small)
open WordMem
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

open Uniform2752.Digest (Place)
open Attached.Route (height)
open Stores.Owner.LogRows (OffCursor)
open Stores.Owner.Heap (width)
open TopSeek (word)

variable {h : Height} {s t u v : MachineState} {j i k n : ℕ} {p : Place}


namespace Reserve
variable {f g c : ℕ → ℕ} {m d : ℕ}

open Stores.Owner (Nodes rowEnd)
open Stores.Owner.Heap (FitsRows)
open Stores.Owner.LogRows (caps fits)

def scheduled : List ℕ → ℕ → ℕ
  | [],_ => 0
  | z::zs,i => i*charge i z + scheduled zs (2*i)

def stop : List ℕ → ℕ → ℕ
  | [],i => i
  | _::zs,i => stop zs (2*i)

theorem block (lo : 1 ≤ i) (same : ∀ k < i, f (i+k) = n) :
    total f (2*i-1) = total f (i-1) + i*n := by
  have chunk (k : ℕ) (le : k ≤ i) : total f (i-1+k) = total f (i-1) + k*n := by
    induction k with
    | zero => simp only [Nat.zero_mul,Nat.add_zero]
    | succ k ih =>
      rw [show i-1+(k+1) = i-1+k+1 by omega,total,ih (by omega),
        show i-1+k+1 = i+k by omega,same _ le,Nat.succ_mul,Nat.add_assoc]
  rw [show 2*i-1 = i-1+i by omega,chunk i le_rfl]

theorem rows {zs : List ℕ} {a : Word} (nodes : Nodes zs i a s)
    (fit : FitsRows zs i a n) (lo : 1 ≤ i) (ne : i ≠ 3) :
    total (unused s (fun _ => 0)) (stop zs i - 1) =
      total (unused s (fun _ => 0)) (i-1) + scheduled zs i := by
  induction zs generalizing i a with
  | nil => rw [stop,scheduled,Nat.add_zero]
  | cons z zs ih =>
    rw [FitsRows] at fit
    have same (k : ℕ) (lt : k < i) : unused s (fun _ => 0) (i+k) = charge i z := by
      have eq := (frameInterval nodes fit.2.2.1 lt).2
      have cap : capacity s (i+k) = z := by unfold capacity; omega
      rw [unused,cap]
    rw [Nodes] at nodes
    rw [stop,ih nodes.2 fit.2.2.2.2 (by omega) (by omega),block lo same,scheduled,Nat.add_assoc]

theorem allocated (nodes : Nodes (caps h) 1 0x104000 s) :
    funds h s (fun _ => 0) ≤ 383289376 := by
  have endAtRow : stop (caps h) 1 = 2*h.count := by cases h <;> rfl
  have bound : scheduled (caps h) 1 ≤ 383289376 := by cases h <;> decide
  rw [funds,← endAtRow,rows nodes (fits h) le_rfl (by decide)]
  exact (Nat.zero_add _).le.trans bound

theorem initial (a : SearchStart h s t) : funds h t (fun _ => 0) ≤ 383289376 := by
  obtain ⟨_,ready,_⟩ := a.installed
  obtain ⟨u,nodes,prior,_⟩ := ready.allocated
  have eq : funds h t (fun _ => 0) = funds h u (fun _ => 0) := by
    apply totalEq
    intro i lo hi
    have := width h
    have loc := Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.frame_nat (show i < 128 by omega)
    have first : beginAt t i = beginAt u i := by
      rw [beginAt,beginAt,TopSeek.first,TopSeek.first,prior _ (by omega)]
    have lim : limitAt t i = limitAt u i := by
      have off : (8 : Word).toNat = 8 := rfl
      have keep := prior (framePtr i+8) (by rw [BitVec.toNat_add_of_lt (by omega)]; omega)
      unfold limitAt TopSeek.word
      rw [show alignToDword (BitVec.ofNat 64 8) = 8 from rfl,keep]
    rw [unused,unused,capacity,capacity,first,lim]
  rw [eq]
  exact allocated nodes

def slotsScheduled : List ℕ → ℕ → ℕ
  | [],_ => 0
  | z::zs,i => i*z + slotsScheduled zs (2*i)

theorem slotCapacity_rows {zs : List ℕ} {a : Word} (nodes : Nodes zs i a s)
    (fit : FitsRows zs i a n) (lo : 1 ≤ i) :
    total (capacity s) (stop zs i - 1) = total (capacity s) (i-1) + slotsScheduled zs i := by
  induction zs generalizing i a with
  | nil => rw [stop,slotsScheduled,Nat.add_zero]
  | cons z zs ih =>
    rw [FitsRows] at fit
    have same (k : ℕ) (lt : k < i) : capacity s (i+k) = z := by
      have eq := (frameInterval nodes fit.2.2.1 lt).2
      unfold capacity
      omega
    rw [Nodes] at nodes
    rw [stop,ih nodes.2 fit.2.2.2.2 (by omega),block lo same,slotsScheduled,Nat.add_assoc]

theorem slotCredit_initial (start : SearchStart h s t) :
    slotCredit h t (fun _ => 0) = slotsScheduled (caps h) 1 := by
  obtain ⟨_,ready,_⟩ := start.installed
  obtain ⟨u,nodes,prior,_⟩ := ready.allocated
  have eq : slotCredit h t (fun _ => 0) = total (capacity u) (2*h.count-1) := by
    apply totalEq
    intro i lo hi
    have := width h
    have loc := Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.frame_nat (show i < 128 by omega)
    have first : beginAt t i = beginAt u i := by
      rw [beginAt,beginAt,TopSeek.first,TopSeek.first,prior _ (by omega)]
    have lim : limitAt t i = limitAt u i := by
      have off : (8 : Word).toNat = 8 := rfl
      have keep := prior (framePtr i+8) (by rw [BitVec.toNat_add_of_lt (by omega)]; omega)
      unfold limitAt TopSeek.word
      rw [show alignToDword (BitVec.ofNat 64 8) = 8 from rfl,keep]
    rw [Nat.sub_zero,capacity,capacity,first,lim]
  have endAtRow : stop (caps h) 1 = 2*h.count := by cases h <;> rfl
  rw [eq,← endAtRow,slotCapacity_rows nodes (fits h) le_rfl] <;> rfl

theorem slotCredit_initial_values (start : SearchStart h s t) :
    slotCredit h t (fun _ => 0) =
      (match h with | .four => 54916 | .five => 56420 | .six => 63620) := by
  rw [slotCredit_initial start]
  cases h <;> rfl

#print axioms block
#print axioms rows
#print axioms allocated
#print axioms initial
end Reserve
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
