import SignLogA5Spine2752

/-! See SignLogA5Spine2752.md. -/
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

open Stores.Owner.Heap (Active Waiting)
open Stores.Owner.Lazy (source peer count partner)
variable {A c e : ℕ → ℕ}

open TopSeek (loc)

structure Supplied (h : Height) (c : ℕ → ℕ) (s t : MachineState) (i n : ℕ) : Prop where
  lo : 1 ≤ i
  hi : i < h.count
  room : i = 1 ∨ endAt s i < limitAt s i
  draw : Drawn c i n
  step : (word s (framePtr i) 24).toNat = n
  other : (word t (framePtr i) 24).toNat = n
  zero : word s (framePtr i) 28 = 0
  zero' : word t (framePtr i) 28 = 0

theorem Await.supplied (a : Await h c s t i n) (src : j = source i n)
    (l : Update s u j 1) (r : Update t v j 1) :
    Supplied h (bump c j 1) u v i n := by
  subst j
  have := width h
  have lo := a.lo
  have hi := a.hi
  have bound : i < 128 := by omega
  have ne : source i n ≠ i := by unfold source; omega
  obtain ⟨step,draw⟩ := a.left.fulfilled l lo
  refine ⟨lo,hi,?_,draw,step,(a.right.fulfilled r lo).1,?_,?_⟩
  · have lim : limitAt u i = limitAt s i := congrArg BitVec.toNat (l.field bound 8 (.inl rfl))
    rw [lim,l.length bound,if_neg (Ne.symm ne),Nat.mul_zero,Nat.add_zero]
    exact a.room
  · rw [word,show alignToDword (BitVec.ofNat 64 28) = 24 from rfl,l.untouched bound ne]
    exact a.left.cursor
  · rw [word,show alignToDword (BitVec.ofNat 64 28) = 24 from rfl,r.untouched bound ne]
    exact a.right.cursor

theorem Spine.supply (a : Spine h c s t j) (lo : 1 < j) (rest : Resting h A c s t j)
    (l : Update s u j 1) (r : Update t v j 1)
    (own : j < h.count → Rest A (bump c j 1) u v j) :
    ∃ n, j = source (j/2) n ∧ Spine h (bump c j 1) u v (j/2) ∧
      Resting h A (bump c j 1) u v (j/2) ∧ Supplied h (bump c j 1) u v (j/2) n := by
  obtain ⟨n,src,prev,last⟩ := a.pop lo
  exact ⟨n,src,prev.returnTo src l r,rest.returnTo src l r own,last.supplied src l r⟩

theorem readyAfter (a : Active h s c) (lo : 1 ≤ i) (hi : i < h.count)
    (step : (word s (framePtr i) 24).toNat = n) (draw : Drawn c i n)
    (pc : s.pc = loc h.seek 18) (ptr : s.getReg .x4 = framePtr (source i n)) :
    Deep.Ready h s i n := by
  have link := (a.cells (source i n) (by unfold source; omega) (by unfold source; omega)).parent
  rw [show source i n / 2 = i by unfold source; omega] at link
  exact ⟨a.row lo hi step draw.available (Nat.zero_le _),pc,ptr,link⟩

theorem deepRest {L : Finset (Slot h)} (l : Returned h A c s u j n k)
    (r : Returned h A c t v j n k) (book : Book A (bump c j 1) L u v)
    (deep : 1 < j) (hi : j < h.count) (draw : Drawn c j n) :
    Rest A (bump c j 1) u v j := by
  have next := drawnBump deep draw
  exact .paused deep next l.row.seen (pauseRow book.left hi next l.row l.saved)
    (pauseRow book.right hi next r.row r.saved)

#print axioms Await.supplied
#print axioms Spine.supply
#print axioms readyAfter
#print axioms deepRest
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
