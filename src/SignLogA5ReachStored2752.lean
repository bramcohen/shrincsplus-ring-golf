import SignLogA5ReachMatch2752

/-! Store the returned deep record once, on the physical state. See A5Reach2752.md. -/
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

open Alias29.U2752.LogHeap.Logical (Stored TwinSpec)
open HT3.Matched (old equal)
open Stores.Owner.Heap (slot_eq)
variable {h : Height} {s t u v : MachineState} {A c : ℕ → ℕ} {L : Finset (Slot h)}
  {j n i m : ℕ} {a : BitVec 256} {p q : Option ℕ}

open Stores.Owner.Heap (Active width)
open TopSeek (word loc)

open Uniform2752.Digest (Place)
open OwnerMatched (request)

open RowWindow (Charge)
variable {b : MachineState} {k r : ℕ}

theorem MatchedRow.billed (x : MatchedRow h A c b s j n k r) (oracle : Hash)
    (deep : 4 ≤ j) (hi : j < h.count) (room : endAt s j < limitAt s j)
    (table : HT3.Matched.Table s (c j) m) (draw : Drawn c j n) :
    ∃ u p, Charge oracle s u 1 (7*c j+72) ∧
      WriteAt h A c j s u (oracle (request s)) m p ∧
      TwinSpec s (oracle (request s)) (c j) p ∧ Returned h A c s u j n (k+r+1) := by
  have lo : 1 < j := by omega
  have parent : TopHash.parent s ≠ s.getReg .x6 :=
    fun eq => Nat.not_lt.mpr deep ((x.layout.branch lo hi x.hit.ptr (x.active hi).root).mp eq)
  have low : 0x2060 ≤ (s.getReg .x4).toNat := by
    rw [x.hit.ptr,Lazy.frame_nat (by have := width h; omega)]
    omega
  have ready := matchReady x.hit x.row lo x.before.ports
  obtain ⟨u,i,p,path,trace,bound,pc,out,first⟩ :=
    chargedMatch oracle x.hit.pc ready table parent low (x.active hi).pass
  have back : WriteAt h A c j s u (oracle (request s)) m p :=
    ⟨x.layout,lo,hi,x.hit.ptr,room,out⟩
  exact ⟨u,p,bill,back,first,
    back.returned (x.active hi) x.space pc draw x.row x.hit⟩

theorem MatchCut.billed {x : Paid} (cut : MatchCut x A c L s s j n k r)
    (deep : 4 ≤ j) :
    ∃ u, Charge x.h s u 1 (7*c j+72) ∧ StableWords s u ∧
      Sound A (bump c j 1) L u u ∧ Returned h A c s u j n (k+r+1) ∧ Descriptors h x.p u u := by
  obtain ⟨_,_,l,_⟩ := cut.rows
  have w := cut.both
  have op := w.ok.book.operands l.hit l.hit cut.deep cut.hi cut.draw
  obtain ⟨m,table,_⟩ := w.ok.book.tables cut.deep cut.hi l.hit.ptr l.hit.ptr cut.room rfl rfl
  obtain ⟨u,p,bill,put,first,out⟩ := l.billed x.h deep cut.hi cut.room table cut.draw
  have desc := Transfer.update h out.update put.stable out.tree
  exact ⟨u,bill,put.stable,w.ok.stored op put put first first l.space l.space,out,
    w.ctx.desc.move desc desc⟩

#print axioms MatchedRow.billed
#print axioms MatchCut.billed
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
