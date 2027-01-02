import SignLogCapChildProgress2752

/-! See docs/reduction/SignLogCapChildInsert2752.md, "One recursive extension". -/
namespace Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.LogHeads.Bucket.Site (ChildReady ControlMemory)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (Held ExtensionMemory)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert.Layout (bump)
open Alias29.U2752.SignerLog.Scan.TargetStages.Issue (Prefix ownerStop)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Heap (Placed endAt)
set_option autoImplicit false
set_option maxHeartbeats 1800000

open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (CacheOK Frozen decoded)
open OwnerMatched (request)

open Lazy (ScanData ScanSuffix count AtRow siteHeight Batch sameTag SavedIndex)
open Alias29.U2752.Signer.Scan.Stores.Owner.Lazy renaming source → drawIndex, peer → peerIndex
open Heap (rowModulus)
open TopSeek (word)

variable {h : Height} {s t entry : MachineState} {i j n k : Nat}
  {c : Nat → Nat} {v : Nat → Nat → RowLabel} {x : RowLabel} {zs : List RowLabel}

open ShrincsGolfCandidate.Match (disc)
open Uniform2752.GiveUp.LogRows.Orders (stopStep emitHalfStep)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (joinHeader joinValue)
variable {us vs result rest : List RowLabel} {y : RowLabel} {g : Hash} {pos : Word}
  {l : OwnerOffer.Tree} {m : Nat}

open Uniform2752.GiveUp.LogRows.Orders (emitHalfStep_zero le_disc_emitHalfStep)
variable {lists : Nat → List RowLabel}

/-! The spent part of the nonroot reserve in "Local time and reserve". -/

def completedBatches (n : Nat) := n/2 * count n

def tested (h : Height) (s : MachineState) (i : Nat) :=
  let n := (word s (framePtr i) 24).toNat
  completedBatches n +
    ((word s (framePtr i) 28).toNat - (childLayout h).base (peerIndex i n))/32

def costAt (h : Height) (s : MachineState) (c : Nat → Nat) (i : Nat) :=
  800*c i + (if i < h.count then 4*tested h s i else 2000*c i) +
    (if 4 ≤ i then 7*((c i).choose 2) else 0)

def spent (h : Height) (s : MachineState) (c : Nat → Nat) :=
  ∑ i ∈ Finset.Ico 2 (2*h.count), costAt h s c i

theorem completedBatches_next (n : Nat) :
    completedBatches (n+1) = completedBatches n + count n := by
  unfold completedBatches count
  rw [show (n+1+1)/2 = n/2+1 by omega,Nat.mul_add,Nat.mul_one,Nat.mul_comm ((n+1)/2)]

theorem tested_zero (step : (word s (framePtr j) 24).toNat = n)
    (empty : word s (framePtr j) 28 = 0) :
    tested h s j = completedBatches n := by
  simp [tested,step,empty]

theorem tested_saved (saved : SavedIndex (childLayout h) s j n k)
    (endEq : (word s (framePtr (peerIndex j n)) 4).toNat =
      (childLayout h).slot (peerIndex j n) m) (le : k ≤ m) :
    tested h s j = completedBatches n + k := by
  have bound := BitVec.isLt (word s (framePtr (peerIndex j n)) 4)
  rw [endEq] at bound
  simp only [tested,saved.step,saved.cursor,Signer.OwnerTip.w,BitVec.toNat_ofNat]
  unfold Alias29.U2752.LogHeads.Bucket.Site.ChildInsert.Layout.slot at bound ⊢
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem tested_same (same : t.getMem (framePtr i+24) = s.getMem (framePtr i+24)) :
    tested h t i = tested h s i := by
  have words (q : Nat) (hq : q = 24 ∨ q = 28) :
      word t (framePtr i) q = word s (framePtr i) q := by
    have align : alignToDword (BitVec.ofNat 64 q) = 24 := by rcases hq with rfl|rfl <;> rfl
    rw [word,word,align,same]
  simp only [tested,words 24 (.inl rfl),words 28 (.inr rfl)]

variable {b : Nat → Nat}

theorem spent_change (lo : 2 ≤ j) (hi : j < 2*h.count)
    (occ : ∀ i, i ≠ j → b i = c i)
    (mem : ∀ i, 2 ≤ i → i < h.count → i ≠ j →
      t.getMem (framePtr i+24) = s.getMem (framePtr i+24))
    (change : costAt h t b j = costAt h s c j + n) :
    spent h t b = spent h s c + n := by
  let r := Finset.Ico 2 (2*h.count)
  have hj : j ∈ r := Finset.mem_Ico.mpr ⟨lo,hi⟩
  have same : ∑ i ∈ r.erase j, costAt h t b i = ∑ i ∈ r.erase j, costAt h s c i := by
    apply Finset.sum_congr rfl
    intro i hi
    obtain ⟨ne,inside⟩ := Finset.mem_erase.mp hi
    have ix := (Finset.mem_Ico.mp inside).1
    by_cases leaf : i < h.count
    · simp only [costAt,occ i ne,tested_same (h := h) (mem i ix leaf ne)]
    · simp only [costAt,occ i ne,if_neg leaf]
  unfold spent
  rw [← Finset.add_sum_erase r _ hj,← Finset.add_sum_erase r (costAt h s c) hj,
    same,change,Nat.add_right_comm]

theorem spent_root_move (lo : 2 ≤ j) (near : j < 4)
    (keep : ∀ i, 2 ≤ i → i < h.count →
      t.getMem (framePtr i+24) = s.getMem (framePtr i+24)) :
    spent h t (bump c j) = spent h s c + 800 := by
  have min : 4 ≤ h.count := by cases h <;> decide
  have hi : j < h.count := by omega
  refine spent_change lo (by omega) (fun i ne => by simp [bump,ne])
    (fun i low high _ => keep i low high) ?_
  simp only [costAt,show bump c j j = c j + 1 by simp [bump],if_pos hi,if_neg (Nat.not_le.mpr near),
    tested_same (h := h) (keep j lo hi)]
  omega

#print axioms spent_root_move
end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
