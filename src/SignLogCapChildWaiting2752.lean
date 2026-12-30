import SignLogCapChildStartup2752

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

variable {D : Nat → Prop} {u : MachineState} {b d : Nat → Nat}

def Waiting (h : Height) (lists : Nat → List RowLabel) (v : Nat → Nat → RowLabel)
    (D : Nat → Prop) (s : MachineState) (c : Nat → Nat) :=
  ∀ i, 2 ≤ i → i < h.count → D i → Paused h lists v s c i

structure Demand (D : Nat → Prop) (j : Nat) : Prop where
  below : ∀ i, j ≤ i → D i
  parent : ∀ i, 2 ≤ i → D i → 2*i ≠ j ∧ 2*i+1 ≠ j

def suspend (D : Nat → Prop) (j i : Nat) := D i ∧ i ≠ j

theorem Demand.child (a : Demand D j) (lo : 2 ≤ j) (n : Nat) :
    Demand (suspend D j) (drawIndex j n) := by
  unfold drawIndex
  refine ⟨fun i hi => ⟨a.below i (by omega),by omega⟩,?_⟩
  rintro i _ ⟨_,ne⟩
  omega

theorem Waiting.hide (a : Waiting h lists v D s c) (j : Nat) :
    Waiting h lists v (suspend D j) s c :=
  fun i lo hi di => a i lo hi di.1

theorem Waiting.same (a : Waiting h lists v D s c)
    (keep : ∀ i, 2 ≤ i → i < h.count → D i →
      t.getMem (framePtr i+24) = s.getMem (framePtr i+24)) :
    Waiting h lists v D t c :=
  fun i lo hi di => (a i lo hi di).move (keep i lo hi di) rfl rfl rfl

theorem Waiting.complete (a : Waiting h lists v (suspend D j) s c) (w : Demand D j)
    (keep : ∀ i, 2 ≤ i → i < h.count → i ≠ j →
      t.getMem (framePtr i+24) = s.getMem (framePtr i+24))
    (saved : j < h.count → Paused h lists v t (bump c j) j) :
    Waiting h lists v D t (bump c j) := by
  intro i lo hi di
  by_cases same : i = j
  · subst i
    exact saved hi
  obtain ⟨left,right⟩ := w.parent i lo di
  exact (a i lo hi ⟨di,same⟩).move (keep i lo hi same)
    (by simp [bump,same]) (by simp [bump,left]) (by simp [bump,right])

theorem cursorApart (ix : i < 128) (jx : j < 128) (ne : i ≠ j) :
    framePtr i + 24 ≠ framePtr j ∧ framePtr i + 24 ≠ framePtr j + 24 := by
  have fi := Lazy.frame_nat ix
  have fj := Lazy.frame_nat jx
  have off : (24 : Word).toNat = 24 := rfl
  have a := BitVec.toNat_add_of_lt (show (framePtr i).toNat + (24 : Word).toNat < 2^64 by omega)
  have b := BitVec.toNat_add_of_lt (show (framePtr j).toNat + (24 : Word).toNat < 2^64 by omega)
  constructor <;> intro eq <;> rw [eq] at a <;> omega

theorem Waiting.cursor (a : Waiting h lists v (suspend D j) s c) (jx : j < 128)
    (mem : ∀ z, z ≠ framePtr j+24 → t.getMem z = s.getMem z) :
    Waiting h lists v (suspend D j) t c := by
  have := (Heap.width h).2
  exact a.same (fun i _ hi di => mem _ (cursorApart (by omega : i < 128) jx di.2).2)

end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
