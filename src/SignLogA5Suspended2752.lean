import SignLogA5Indexed2752

/-! See SignLogA5Spine2752.md. -/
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

open Stores.Owner.Heap (Active Waiting)
open Stores.Owner.Lazy (source peer count partner)
variable {A c e : ℕ → ℕ}

structure Paused (A : ℕ → ℕ) (s : MachineState) (j n k : ℕ) : Prop where
  step : (word s (framePtr j) 24).toNat = n
  cursor : word s (framePtr j) 28 = w (A (peer j n)+32*k)

inductive Rest (A c : ℕ → ℕ) (s t : MachineState) (j : ℕ) : Prop where
  | idle {n : ℕ} (l : Waiting s c j n) (r : Waiting t c j n)
  | paused {n k : ℕ} (deep : 1 < j) (draw : Drawn c j n) (seen : k ≤ count n)
      (l : Paused A s j n k) (r : Paused A t j n k)

def Resting (h : Height) (A c : ℕ → ℕ) (s t : MachineState) (exceptNode : ℕ) :=
  ∀ i, 1 ≤ i → i < h.count → i ≠ exceptNode → Rest A c s t i

theorem partnerAddr (l : Layout h A c s) (lo : 1 ≤ j) (hi : j < h.count)
    (draw : Drawn c j n) (seen : k ≤ count n) :
    partner s j n k = w (A (peer j n)+32*k) := by
  have lt : k ≤ c (peer j n) := by rw [draw.otherCount]; exact seen
  exact l.address (by unfold peer; omega) (by unfold peer; omega) lt

theorem Paused.restore (a : Paused A s j n k) (l : Layout h A c s)
    (active : Active h s c) (lo : 1 ≤ j) (hi : j < h.count)
    (draw : Drawn c j n) (seen : k ≤ count n) :
    Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.Row s j n k ∧ word s (framePtr j) 28 = partner s j n k :=
  ⟨active.row lo hi a.step draw.available seen,
    a.cursor.trans (partnerAddr l lo hi draw seen).symm⟩

theorem pauseRow (l : Layout h A c s) (hi : j < h.count) (draw : Drawn c j n)
    (row : Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.Row s j n k) (saved : word s (framePtr j) 28 = partner s j n k) :
    Paused A s j n k :=
  ⟨row.step,saved.trans (partnerAddr l row.low hi draw row.seen)⟩

theorem Resting.fill (r : Resting h A c s t j) (a : Rest A c s t j) :
    Resting h A c s t 0 := by
  intro i lo hi _
  by_cases eq : i = j
  · subst i; exact a
  exact r i lo hi eq

theorem IndexedPairFor.rest {D : MenuRelation} {L : Finset (Slot h)} (f : IndexedPairFor D h A c L p s t u v j n k)
    (child : j = 2 ∨ j = 3) (draw : Drawn c j n) :
    Rest A (bump c j 1) u v j := by
  have size : 3 < h.count := by cases h <;> decide
  have hi : j < h.count := by omega
  have next := drawnBump (by omega : 1 < j) draw
  exact .paused (by omega) next f.left.row.seen
    (pauseRow f.sound.book.left hi next f.left.row f.left.saved)
    (pauseRow f.sound.book.right hi next f.right.row f.right.saved)

#print axioms partnerAddr
#print axioms Paused.restore
#print axioms pauseRow
#print axioms Resting.fill
#print axioms IndexedPairFor.rest
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
