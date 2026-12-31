import SignLogA5Suspended2752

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

structure Across (c e : ℕ → ℕ) (s t u v : MachineState) (i : ℕ) : Prop where
  left : u.getMem (framePtr i+24) = s.getMem (framePtr i+24)
  right : v.getMem (framePtr i+24) = t.getMem (framePtr i+24)
  finish : endAt u i = endAt s i
  limit : limitAt u i = limitAt s i
  even : e (2*i) = c (2*i)
  odd : e (2*i+1) = c (2*i+1)

theorem Across.trans {a b : MachineState} {f : ℕ → ℕ} (x : Across c e s t u v i)
    (y : Across e f u v a b i) : Across c f s t a b i :=
  ⟨y.left.trans x.left,y.right.trans x.right,y.finish.trans x.finish,
    y.limit.trans x.limit,y.even.trans x.even,y.odd.trans x.odd⟩

theorem Across.counts (x : Across c e s t u v i) (n : ℕ) :
    e (source i n) = c (source i n) ∧ e (peer i n) = c (peer i n) := by
  have both (k : ℕ) (hk : k = 2*i ∨ k = 2*i+1) : e k = c k := by
    rcases hk with rfl|rfl
    · exact x.even
    · exact x.odd
  exact ⟨both _ (by unfold source; omega),both _ (by unfold peer; omega)⟩

theorem waitMove (a : Waiting s c i n)
    (same : u.getMem (framePtr i+24) = s.getMem (framePtr i+24))
    (counts : e (source i n) = c (source i n) ∧ e (peer i n) = c (peer i n)) :
    Waiting u e i n := by
  refine ⟨?_,?_,counts.1.trans a.fromCount,counts.2.trans a.otherCount⟩
  · rw [word,show alignToDword (BitVec.ofNat 64 24) = 24 from rfl,same]
    exact a.step
  · rw [word,show alignToDword (BitVec.ofNat 64 28) = 24 from rfl,same]
    exact a.cursor

theorem Paused.move (a : Paused A s i n k)
    (same : u.getMem (framePtr i+24) = s.getMem (framePtr i+24)) : Paused A u i n k := by
  constructor
  · rw [word,show alignToDword (BitVec.ofNat 64 24) = 24 from rfl,same]
    exact a.step
  · rw [word,show alignToDword (BitVec.ofNat 64 28) = 24 from rfl,same]
    exact a.cursor

theorem Rest.move (a : Rest A c s t i) (x : Across c e s t u v i) : Rest A e u v i := by
  cases a with
  | idle l r => exact .idle (waitMove l x.left (x.counts _)) (waitMove r x.right (x.counts _))
  | @paused n k deep draw seen l r =>
    exact .paused deep ⟨(x.counts n).1.trans draw.fromCount,(x.counts n).2.trans draw.otherCount⟩
      seen (l.move x.left) (r.move x.right)

theorem Across.update (l : Update s u j n) (r : Update t v j n)
    (hi : i < 128) (ne : j ≠ i) (a : j ≠ 2*i) (b : j ≠ 2*i+1) :
    Across c (bump c j n) s t u v i := by
  refine ⟨l.untouched hi ne,r.untouched hi ne,?_,congrArg BitVec.toNat (l.field hi 8 (.inl rfl)),
    by rw [bump,if_neg (Ne.symm a)],by rw [bump,if_neg (Ne.symm b)]⟩
  rw [l.length hi,if_neg (Ne.symm ne),Nat.mul_zero,Nat.add_zero]

#print axioms Across.trans
#print axioms Across.counts
#print axioms waitMove
#print axioms Paused.move
#print axioms Rest.move
#print axioms Across.update
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
