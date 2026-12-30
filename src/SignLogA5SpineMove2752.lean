import SignLogA5Supply2752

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

theorem cursorUpdate (hi : j < 128)
    (mem : ∀ z, z ≠ framePtr j+24 → u.getMem z = s.getMem z) : Update s u j 0 := by
  have ne : framePtr j ≠ framePtr j+24 := by
    intro eq
  refine ⟨hi,?_,?_,fun z _ _ _ diff => mem z diff⟩
  · rw [TopSeek.first,TopSeek.first,mem _ ne]
  · rw [endAt,endAt,word,word,show alignToDword (BitVec.ofNat 64 4) = 0 from rfl,
      BitVec.add_zero,mem _ ne,Nat.mul_zero,Nat.add_zero]

theorem scanUpdate (hi : j < 128) (l : Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.Change (Deep.linked h s) u j) :
    Update s u j 0 := cursorUpdate hi l.mem

theorem offUpdate (l : OffCursor s u) : Update s u 1 0 := cursorUpdate (by decide) l

theorem Across.zero (l : Update s u j 0) (r : Update t v j 0)
    (hi : i < 128) (ne : i ≠ j) : Across c c s t u v i := by
  refine ⟨l.untouched hi (Ne.symm ne),r.untouched hi (Ne.symm ne),?_,
    congrArg BitVec.toNat (l.field hi 8 (.inl rfl)),rfl,rfl⟩
  rw [l.length hi]
  simp

theorem Resting.cursor (a : Resting h A c s t j) (l : Update s u j 0) (r : Update t v j 0) :
    Resting h A c u v j := by
  have := width h
  exact a.move (fun i lo hi ne => Across.zero l r (by omega) ne)

theorem Spine.cursor (a : Spine h c s t j) (l : Update s u j 0) (r : Update t v j 0) :
    Spine h c u v j := by
  have := width h
  exact a.move (fun i lo hi lt => Across.zero l r (by omega) (by omega))

theorem Resting.off (a : Resting h A c s t 1) (l : OffCursor s u) (r : OffCursor t v) :
    Resting h A c u v 1 :=
  a.cursor (offUpdate l) (offUpdate r)

theorem Resting.exhausted (a : Resting h A c s t j) (draw : Drawn c j n)
    (l : Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.Row s j n k) (r : Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.Row t j n k)
    (one : Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.Advanced h (Deep.linked h s) u j n k)
    (two : Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.Advanced h (Deep.linked h t) v j n k) : Resting h A c u v 0 := by
  have hi : j < 128 := by have := l.high; omega
  exact (a.cursor (scanUpdate hi one.toChange) (scanUpdate hi two.toChange)).fill
    (.idle (draw.advance one (Deep.rowLink h l)) (draw.advance two (Deep.rowLink h r)))

#print axioms cursorUpdate
#print axioms scanUpdate
#print axioms offUpdate
#print axioms Across.zero
#print axioms Resting.cursor
#print axioms Spine.cursor
#print axioms Resting.off
#print axioms Resting.exhausted
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
