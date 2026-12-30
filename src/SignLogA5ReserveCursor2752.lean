import SignLogA5ReserveInitial2752

/-! See SignLogA5Reserve2752.md. -/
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
open Stores.Owner.Lazy (peer count)
variable {A : ℕ → ℕ}

def suffix (n k : ℕ) := 50+4*(count n-k)

def owed (A : ℕ → ℕ) (s : MachineState) (i : ℕ) :=
  let ptr := word s (framePtr i) 28
  let n := (word s (framePtr i) 24).toNat
  if i = 1 ∨ ptr = 0 then 0 else suffix n ((ptr.toNat-A (peer i n))/32)

def saved (h : Height) (A : ℕ → ℕ) (s : MachineState) := total (owed A s) (h.count-1)

theorem idle (A : ℕ → ℕ) (zero : word s (framePtr i) 28 = 0) : owed A s i = 0 := by
  simp [owed,zero]

theorem cursorNat (l : Layout h A c s) (lo : 1 ≤ j) (hi : j < h.count)
    (draw : Drawn c j n) (seen : k ≤ count n) (a : Paused A s j n k) :
    (word s (framePtr j) 28).toNat = A (peer j n)+32*k ∧ word s (framePtr j) 28 ≠ 0 := by
  have low : 1 ≤ peer j n := by unfold peer; omega
  have high : peer j n < 2*h.count := by unfold peer; omega
  have b := l.inv.cells _ low high
  have room := b.size.trans b.high
  have cnt := b.count
  have first := b.low
  have base := l.start _ low high
  have len := draw.otherCount
  have addr : (word s (framePtr j) 28).toNat = A (peer j n)+32*k := by
    rw [a.cursor,small (by omega)]
  refine ⟨addr,?_⟩
  intro zero
  rw [zero] at addr
  change 0 = _ at addr
  omega

theorem paused (l : Layout h A c s) (lo : 1 < j) (hi : j < h.count)
    (draw : Drawn c j n) (seen : k ≤ count n) (a : Paused A s j n k) :
    owed A s j = suffix n k := by
  obtain ⟨addr,nz⟩ := cursorNat l lo.le hi draw seen a
  unfold owed
  dsimp only
  rw [if_neg (by simp [nz,show j ≠ 1 by omega]),a.step,addr,
    show (A (peer j n)+32*k-A (peer j n))/32 = k by omega]

theorem other (A : ℕ → ℕ) (a : Update s t j d) (hi : i < 128) (ne : i ≠ j) :
    owed A t i = owed A s i := by
  unfold owed word
  rw [show alignToDword (BitVec.ofNat 64 24) = 24 from rfl,
    show alignToDword (BitVec.ofNat 64 28) = 24 from rfl,a.untouched hi (Ne.symm ne)]

theorem savedChange (l : Update s t j d) (lo : 1 ≤ j) (hi : j < h.count) (A : ℕ → ℕ) :
    saved h A t + owed A s j = saved h A s + owed A t j := by
  have := width h
  exact totalChange lo (by omega : j ≤ h.count-1) (fun i _ lt ne => other A l (by omega) ne)

theorem savedLeaf (l : Update s t j d) (hi : h.count ≤ j) (A : ℕ → ℕ) :
    saved h A t = saved h A s := by
  have := width h
  exact totalEq (fun i _ lt => other A l (by omega) (by omega))

theorem savedRoot (l : Update s t 1 d) (h : Height) (A : ℕ → ℕ) :
    saved h A t = saved h A s := by
  have size : 3 < h.count := by cases h <;> decide
  simpa [owed] using savedChange l le_rfl (by omega : 1 < h.count) A

theorem savedZero (h : Height) (A : ℕ → ℕ)
    (zero : ∀ i, 1 ≤ i → i < h.count → word s (framePtr i) 28 = 0) :
    saved h A s = 0 := by
  have eq : total (owed A s) (h.count-1) = total (fun _ => 0) (h.count-1) :=
    totalEq (fun i lo hi => idle A (zero i lo (by omega)))
  rw [saved,eq]
  generalize h.count-1 = k
  induction k with
  | zero => rfl
  | succ k ih => rw [total,ih]

#print axioms idle
#print axioms cursorNat
#print axioms paused
#print axioms other
#print axioms savedChange
#print axioms savedLeaf
#print axioms savedRoot
#print axioms savedZero
end Reserve
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
