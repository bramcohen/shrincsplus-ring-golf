import SignLogA5ReserveRank2752
import SignLogA5ReachPhysical2752

/-! Physical block accounting for an installed heap. See A5Reach2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height framePtr Lazy)
open Stores.Owner.Heap (Inventory PairedInventory Update bump beginAt endAt limitAt Drawn)
open Cache (Slot Paired addrOf)
open Signer.OwnerTip (w read small)
open WordMem
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

open Uniform2752.Digest (Place)
open Attached.Route (height)
open Stores.Owner.LogRows (JoinHeaders OffCursor)
open Stores.Owner.Heap (width)
open TopSeek (word)

variable {h : Height} {s t u v : MachineState} {j i k n : ℕ} {p : Place}


namespace Reserve
variable {f g c : ℕ → ℕ} {m d : ℕ}

open Stores.Owner (Nodes rowEnd)
open Stores.Owner.Heap (FitsRows)
open Stores.Owner.LogRows (caps fits)

def slotBlocks (n j : ℕ) : ℕ := if j < n then 2 else 51

def blockLeft (n : ℕ) (s : MachineState) (c : ℕ → ℕ) (j : ℕ) : ℕ :=
  slotBlocks n j * (capacity s j - c j)

def heapBlocks (h : Height) (s : MachineState) (c : ℕ → ℕ) : ℕ :=
  total (blockLeft h.count s c) (2*h.count-1)

theorem heapSame (a : Update s u j m) (h : Height) (c : ℕ → ℕ) :
    heapBlocks h u c = heapBlocks h s c := by
  have := width h
  apply totalEq
  intro i lo hi
  rw [blockLeft,blockLeft,capKeep a (by omega)]

theorem heapDebit (inv : Inventory h s c) (lo : 1 ≤ j) (hi : j < 2*h.count)
    (room : endAt s j < limitAt s j) (a : Update s u j 1) :
    heapBlocks h u (bump c j 1) + slotBlocks h.count j = heapBlocks h s c := by
  rw [heapSame a]
  have delta : blockLeft h.count s (bump c j 1) j + slotBlocks h.count j =
      blockLeft h.count s c j := by
    have le := available inv lo hi room
    rw [blockLeft,blockLeft,bump,if_pos rfl,← Nat.mul_succ]
    congr 1
    omega
  have step := totalChange (g := blockLeft h.count s (bump c j 1))
    (f := blockLeft h.count s c) (n := 2*h.count-1) lo (by omega)
    (by intro i _ _ ne; rw [blockLeft,blockLeft,bump,if_neg ne])
  unfold heapBlocks
  omega

def scheduledBlocks (n : ℕ) : List ℕ → ℕ → ℕ
  | [],_ => 0
  | z::zs,i => i * (slotBlocks n i * z) + scheduledBlocks n zs (2*i)

theorem blockRows {zs : List ℕ} {a : Word} (nodes : Nodes zs i a s)
    (fit : FitsRows zs i a n) (lo : 1 ≤ i) :
    total (blockLeft n s (fun _ => 0)) (stop zs i - 1) =
      total (blockLeft n s (fun _ => 0)) (i-1) + scheduledBlocks n zs i := by
  induction zs generalizing i a with
  | nil => rw [stop,scheduledBlocks,Nat.add_zero]
  | cons z zs ih =>
    rw [FitsRows] at fit
    have same (k : ℕ) (lt : k < i) :
        blockLeft n s (fun _ => 0) (i+k) = slotBlocks n i * z := by
      have eq := (frameInterval nodes fit.2.2.1 lt).2
      have cap : capacity s (i+k) = z := by unfold capacity; omega
      have size := fit.2.2.2.1
      have weight : slotBlocks n (i+k) = slotBlocks n i := by
        unfold slotBlocks
        split at size <;> split_ifs <;> omega
      rw [blockLeft,cap,weight,Nat.sub_zero]
    rw [Nodes] at nodes
    rw [stop,ih nodes.2 fit.2.2.2.2 (by omega),block lo same,scheduledBlocks,Nat.add_assoc]

theorem allocatedBlocks (nodes : Nodes (caps h) 1 0x104000 s) :
    heapBlocks h s (fun _ => 0) ≤ 788936 := by
  have endAtRow : stop (caps h) 1 = 2*h.count := by cases h <;> rfl
  have bound : scheduledBlocks h.count (caps h) 1 ≤ 788936 := by cases h <;> decide
  rw [heapBlocks,← endAtRow,blockRows nodes (fits h) le_rfl]
  exact (Nat.zero_add _).le.trans bound

theorem initialBlocks (a : SearchStart h s t) : heapBlocks h t (fun _ => 0) ≤ 788936 := by
  obtain ⟨_,ready,_⟩ := a.installed
  obtain ⟨u,nodes,prior,_⟩ := ready.allocated
  have eq : heapBlocks h t (fun _ => 0) = heapBlocks h u (fun _ => 0) := by
    apply totalEq
    intro i lo hi
    have := width h
    have loc := Lazy.frame_nat (show i < 128 by omega)
    have first : beginAt t i = beginAt u i := by
      rw [beginAt,beginAt,TopSeek.first,TopSeek.first,prior _ (by omega)]
    have lim : limitAt t i = limitAt u i := by
      have off : (8 : Word).toNat = 8 := rfl
      have keep := prior (framePtr i+8) (by rw [BitVec.toNat_add_of_lt (by omega)]; omega)
      unfold limitAt TopSeek.word
      rw [show alignToDword (BitVec.ofNat 64 8) = 8 from rfl,keep]
    rw [blockLeft,blockLeft,capacity,capacity,first,lim]
  rw [eq]
  exact allocatedBlocks nodes

#print axioms heapSame
#print axioms heapDebit
#print axioms blockRows
#print axioms allocatedBlocks
#print axioms initialBlocks
end Reserve
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
