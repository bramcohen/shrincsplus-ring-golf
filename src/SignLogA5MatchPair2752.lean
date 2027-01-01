import SignLogA5MatchResume2752

/-! See SignLogA5MatchResume2752.md. -/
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

open Alias29.U2752.LogHeap.Logical (Stored TwinSpec)
open HT3.Matched (old equal)
open Stores.Owner.Heap (slot_eq)
variable {h : Height} {s t u v : MachineState} {A c : ℕ → ℕ} {L : Finset (Slot h)}
  {j n i m : ℕ} {a : BitVec 256} {p q : Option ℕ}

open Stores.Owner.Heap (Active width)
open TopSeek (word loc)

open Uniform2752.Digest (Place)
open OwnerMatched (request)

structure MatchedRow (h : Height) (A c : ℕ → ℕ) (b s : MachineState) (j n k r : ℕ) : Prop where
  before : Active h b c
  row : Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.Row b j n k
  hit : Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.Hit h (Deep.linked h b) s j n k r
  space : Spacing h s
  layout : Layout h A c s

variable {b d : MachineState} {k r : ℕ}

theorem MatchedRow.active (x : MatchedRow h A c b s j n k r) (hi : j < h.count) :
    Active h s c :=
  Deep.Outcome.active (p := some r) (n := n) (k := k) x.hit x.before x.row.low hi

theorem MatchedRow.run (x : MatchedRow h A c b s j n k r) (oracle : Hash)
    (deep : 4 ≤ j) (hi : j < h.count) (room : endAt s j < limitAt s j)
    (table : HT3.Matched.Table s (c j) m) (draw : Drawn c j n) :
    ∃ u p i, Issue.Prefix image oracle Issue.ownerStop s u i ∧
      Issue.TracePrefix oracle Issue.ownerStop s u i [request s] ∧ i ≤ 7*c j+55 ∧
      WriteAt h A c j s u (oracle (request s)) m p ∧
      TwinSpec s (oracle (request s)) (c j) p ∧ Returned h A c s u j n (k+r+1) := by
  have lo : 1 < j := by omega
  have parent : TopHash.parent s ≠ s.getReg .x6 :=
    fun eq => Nat.not_lt.mpr deep ((x.layout.branch lo hi x.hit.ptr (x.active hi).root).mp eq)
  have low : 0x2060 ≤ (s.getReg .x4).toNat := by
    rw [x.hit.ptr,Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.frame_nat (by have := width h; omega)]
    omega
  have ready := matchReady x.hit x.row lo x.before.ports
  obtain ⟨u,i,p,path,trace,bound,pc,out,first⟩ :=
    matchWalk oracle x.hit.pc ready table parent low (x.active hi).pass
  have back : WriteAt h A c j s u (oracle (request s)) m p :=
    ⟨x.layout,lo,hi,x.hit.ptr,room,out⟩
  exact ⟨u,p,i,path,trace,bound,back,first,
    back.returned (x.active hi) x.space pc draw x.row x.hit⟩

def JoinAnswers (q g : Hash) (p : Place) :=
  ∀ {s : MachineState}, (TopHash.header s).toNat % 4096 = 1536 →
    (s.getMem 0x2008).toNat = Packets.pos p → g (request s) = q (request s)

theorem Sound.matchPair (ok : Sound A c L s t) (oracle : Hash) (pos : Place) {g : Hash}
    (answers : JoinAnswers oracle g pos)
    (l : MatchedRow h A c b s j n k r) (z : MatchedRow h A c d t j n k r)
    (deep : 4 ≤ j) (hi : j < h.count) (draw : Drawn c j n)
    (room : endAt s j < limitAt s j) (limit : limitAt t j = limitAt s j)
    (desc : TopSeek.word t (framePtr (j/2)) 12 = TopSeek.word s (framePtr (j/2)) 12)
    (header : t.getMem (framePtr j+32) = s.getMem (framePtr j+32))
    (tag : (s.getMem (framePtr j+32)).toNat % 4096 = 1536)
    (tree : t.getMem 0x2008 = s.getMem 0x2008)
    (place : (s.getMem 0x2008).toNat = Packets.pos pos)
    (same : t.getReg .x26 = s.getReg .x26) :
    ∃ u v, OwnerWalkFor oracle g pos s t u v (7*c j+55) ∧ Sound A (bump c j 1) L u v ∧
      Returned h A c s u j n (k+r+1) ∧ Returned h A c t v j n (k+r+1) ∧
      (∃ m flag, HT3.Matched.Table s (c j) m ∧
        WriteAt h A c j s u (oracle (OwnerMatched.request s)) m flag) ∧ v.getReg .x26 = u.getReg .x26 := by
  have lo : 1 < j := by omega
  have other : endAt t j < limitAt t j := by
    rw [limit,ok.book.frames.finish (by omega : 1 ≤ j) (by omega)]
    exact room
  have op := ok.book.operands l.hit z.hit lo hi draw
  have eq := op.request ok.book lo hi l.hit.ptr z.hit.ptr header tree
  obtain ⟨m,left,right⟩ := ok.book.tables lo hi l.hit.ptr z.hit.ptr room limit desc
  obtain ⟨u,p,i,path,physicalTrace,bound,one,first,x⟩ := l.run oracle deep hi room left draw
  obtain ⟨v,q,o,path',trace,le,two,second,y⟩ := z.run g deep hi other right draw
  have tag' : (TopHash.header s).toNat % 4096 = 1536 := by rw [TopHash.header,l.hit.ptr,tag]
  rw [eq,answers tag' place] at two second
  have twins := ok.book.twins l.hit.ptr z.hit.ptr (by omega) (by omega) first second
  subst q
  have allowed : permitted (.leaf pos) (request t) := by
    rw [eq]
    exact joinAllowed tag' place
  refine ⟨u,v,⟨one.stable,two.stable,⟨i,⟨path,[request s],physicalTrace,by
      intro q hq
      rw [List.mem_singleton] at hq
      rw [hq,← eq]
      exact allowed⟩,bound⟩,o,⟨path',[request t],trace,?_⟩,le⟩,
    ok.stored op one two first second l.space z.space,x,y,⟨m,p,left,one⟩,veto one.out two.out same⟩
  intro query mem
  rw [List.mem_singleton] at mem
  rw [mem]
  exact allowed

#print axioms MatchedRow.active
#print axioms MatchedRow.run
#print axioms Sound.matchPair
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
