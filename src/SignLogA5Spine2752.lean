import SignLogA5Across2752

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

structure Await (h : Height) (c : ℕ → ℕ) (s t : MachineState) (i n : ℕ) : Prop where
  lo : 1 ≤ i
  hi : i < h.count
  room : i = 1 ∨ endAt s i < limitAt s i
  left : Waiting s c i n
  right : Waiting t c i n

inductive Spine (h : Height) (c : ℕ → ℕ) (s t : MachineState) : ℕ → Prop where
  | root : Spine h c s t 1
  | push {i n : ℕ} (prev : Spine h c s t i) (a : Await h c s t i n) :
      Spine h c s t (source i n)

theorem Await.move (a : Await h c s t i n) (x : Across c e s t u v i) :
    Await h e u v i n :=
  ⟨a.lo,a.hi,by rw [x.finish,x.limit]; exact a.room,
    waitMove a.left x.left (x.counts n),waitMove a.right x.right (x.counts n)⟩

theorem Spine.move (a : Spine h c s t j)
    (keep : ∀ i, 1 ≤ i → i < h.count → i < j → Across c e s t u v i) :
    Spine h e u v j := by
  induction a with
  | root => exact .root
  | @push i n prev frame ih =>
    have := frame.lo
    have lt : i < source i n := by unfold source; omega
    exact .push (ih (fun k lo hi below => keep k lo hi (below.trans lt)))
      (frame.move (keep i frame.lo frame.hi lt))

theorem Spine.pop (a : Spine h c s t j) (lo : 1 < j) :
    ∃ n, j = source (j/2) n ∧ Spine h c s t (j/2) ∧ Await h c s t (j/2) n := by
  cases a with
  | root => omega
  | @push i n prev frame =>
    rw [show source i n / 2 = i by unfold source; omega]
    exact ⟨n,rfl,prev,frame⟩

theorem Spine.returnTo (a : Spine h c s t i) (src : j = source i n)
    (l : Update s u j 1) (r : Update t v j 1) :
    Spine h (bump c j 1) u v i := by
  have := width h
  apply a.move
  intro k lo hi lt
  unfold source at src
  exact Across.update l r (by omega) (by omega) (by omega) (by omega)

theorem Resting.returnTo (a : Resting h A c s t j) (src : j = source i n)
    (l : Update s u j 1) (r : Update t v j 1)
    (own : j < h.count → Rest A (bump c j 1) u v j) :
    Resting h A (bump c j 1) u v i := by
  have := width h
  intro k lo hi ne
  by_cases eq : k = j
  · subst k; exact own hi
  unfold source at src
  exact (a k lo hi eq).move (Across.update l r (by omega) (Ne.symm eq) (by omega) (by omega))

theorem Resting.skip (a : Resting h A c s t 0) (j : ℕ) : Resting h A c s t j :=
  fun i lo hi _ => a i lo hi (by omega)

theorem Resting.move (a : Resting h A c s t j)
    (keep : ∀ i, 1 ≤ i → i < h.count → i ≠ j → Across c e s t u v i) :
    Resting h A e u v j :=
  fun i lo hi ne => (a i lo hi ne).move (keep i lo hi ne)

#print axioms Await.move
#print axioms Spine.move
#print axioms Spine.pop
#print axioms Spine.returnTo
#print axioms Resting.returnTo
#print axioms Resting.skip
#print axioms Resting.move
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
