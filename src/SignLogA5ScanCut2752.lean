import SignLogA5ScanState2752

/-! See SignLogA5Induction2752.md. -/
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

open Stores.Owner.Heap (Active)
open Alias29.U2752.LogCap.OwnerPass (slots credit)
open Reserve (rank suffix)
variable {A c : ℕ → ℕ} {L : Finset (Slot h)} {x : Paid} {a b : MachineState}
  {B M : ℕ}
variable {result : Option ℕ} {r : ℕ} {l o : MachineState}

def HandleMatch (x : Paid) (h : Height) (a b : MachineState) (B : ℕ) :=
  ∀ {A c : ℕ → ℕ} {L : Finset (Slot h)} {u v j n k r},
    Held a b u v → MatchCut x A c L u v j n k r →
    rank A c L u j - 40 < B → Within x a b u v (rank A c L u j - 40)

theorem Scanning.run (cut : Scanning x A c L s t j n k B)
    (held : Held a b s t) (ih : Smaller x h a b B) (matchStep : HandleMatch x h a b B)
    (walk : OwnerWalk x.h x.p s t u v (M+Deep.price n k result)) (cost : M ≤ 28)
    (l : Deep.Outcome h s u j n k result) (r : Deep.Outcome h t v j n k result) :
    Within x a b s t B := by
  have lo := cut.deep
  have hi := cut.hi
  have := width h
  have bound : j < 128 := by omega
  have left := scanUpdate bound l.change
  have right := scanUpdate bound r.change
  have next := cut.both.scan lo hi l r
  have path := cut.spine.cursor left right
  cases result with
  | none =>
    change Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.Advanced h (Deep.linked h s) u j n k at l
    change Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.Advanced h (Deep.linked h t) v j n k at r
    have ready : Seeking x A c L u v j :=
      ⟨next,lo.le,by omega,l.pc,r.pc,l.ptr,r.ptr,path,
        cut.rest.exhausted cut.draw cut.left cut.right l r⟩
    have charge := cut.balance.empty lo hi left l.cursor
    exact ih.walk held walk (.seek ready) (by omega) (by rw [Deep.price]; omega)
  | some i =>
    change Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.Hit h (Deep.linked h s) u j n k i at l
    change Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.Hit h (Deep.linked h t) v j n k i at r
    have saved := l.saved (Deep.rowLink h cut.left)
    have charge := cut.balance.hit lo hi left next.ok.book.left cut.draw saved.1 saved.2
    have hit : MatchCut x A c L u v j n k i :=
      ⟨next,lo,hi,scanRoom left cut.room,cut.draw,path,cut.rest.cursor left right,s,t,
        ⟨cut.both.left,cut.left,l,next.space,next.ok.book.left⟩,
        ⟨cut.both.right,cut.right,r,next.other,next.ok.book.right⟩⟩
    have less : rank A c L u j - 40 < B := by omega
    exact (matchStep (walk.held held) hit less).prepend walk (by omega)

theorem NewRow.run (a' : NewRow x A c L s t j n) (held : Held a b s t)
    (ih : Smaller x h a b (rank A c L s j + suffix n 0))
    (hit : HandleMatch x h a b (rank A c L s j + suffix n 0)) :
    Within x a b s t (rank A c L s j + suffix n 0) := by
  obtain ⟨u,v,res,go,_,_,_,l,r⟩ := a'.both.ok.book.fresh x.h x.p a'.deep a'.hi a'.draw a'.left a'.right
  have cut : Scanning x A c L s t j n 0 (rank A c L s j + suffix n 0) :=
    ⟨a'.both,a'.deep,a'.hi,a'.room,a'.draw,a'.spine,a'.rest,a'.left.row,a'.right.row,
      Reserve.freshBalance A c L n a'.zero⟩
  exact cut.run held ih hit go (by decide) l r

theorem Seeking.paused (a' : Seeking x A c L s t j) (hi : j < h.count)
    (room : j = 1 ∨ endAt s j < limitAt s j) (deep : 1 < j) (draw : Drawn c j n)
    (seen : k ≤ Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.count n) (l : Paused A s j n k) (r : Paused A t j n k)
    (held : Held a b s t) (ih : Smaller x h a b (rank A c L s j))
    (hit : HandleMatch x h a b (rank A c L s j)) : Within x a b s t (rank A c L s j) := by
  have f := a'.both
  obtain ⟨one,two⟩ := f.openAt a'.lo a'.hi room
  obtain ⟨row,ptr⟩ := l.restore f.ok.book.left f.left a'.lo hi draw seen
  obtain ⟨row',ptr'⟩ := r.restore f.ok.book.right f.right a'.lo hi draw seen
  obtain ⟨u,v,res,go,_,_,_,first,last⟩ := f.ok.book.suspended x.h x.p deep hi draw
    ⟨row,a'.pc,a'.ptr,one,ptr⟩ ⟨row',a'.pc',a'.ptr',two,ptr'⟩
  have cut : Scanning x A c L s t j n k (rank A c L s j) :=
    ⟨f,deep,hi,room.resolve_left (by omega),draw,a'.spine,a'.rest.skip j,row,row',
      Reserve.pausedBalance f.ok.book.left deep hi draw seen l L⟩
  exact cut.run held ih hit go (by unfold Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.tests; split <;> omega) first last

def HandleMatchBlocks (x : Paid) (h : Height) (a b : MachineState) (B : ℕ) : Prop :=
  ∀ {A c : ℕ → ℕ} {L : Finset (Slot h)} {u v j n k r},
    Held a b u v → MatchCut x A c L u v j n k r →
    rank A c L u j - 40 < B → OwnerBlockRun (SuccessAt x a b) x.h x.p u (blockAllowance c L u)

theorem Scanning.runBlocks (cut : Scanning x A c L s t j n k B)
    (held : Held a b s t) (ih : BlockSmaller x h a b B) (matchStep : HandleMatchBlocks x h a b B)
    (walk : OwnerWalk x.h x.p s t u v (M+Deep.price n k result)) (cost : M ≤ 28)
    (dry : Dry x.h s u (M+Deep.price n k result))
    (l : Deep.Outcome h s u j n k result) (r : Deep.Outcome h t v j n k result) :
    OwnerBlockRun (SuccessAt x a b) x.h x.p s (blockAllowance c L s) := by
  have lo := cut.deep
  have hi := cut.hi
  have := width h
  have bound : j < 128 := by omega
  have left := scanUpdate bound l.change
  have right := scanUpdate bound r.change
  have invariant : blockAllowance c L u = blockAllowance c L s :=
    blockAllowance_keep left (congrArg BitVec.toNat walk.left.quiet.number)
  have next := cut.both.scan lo hi l r
  have path := cut.spine.cursor left right
  cases result with
  | none =>
    change Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.Advanced h (Deep.linked h s) u j n k at l
    change Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.Advanced h (Deep.linked h t) v j n k at r
    have ready : Seeking x A c L u v j :=
      ⟨next,lo.le,by omega,l.pc,r.pc,l.ptr,r.ptr,path,
        cut.rest.exhausted cut.draw cut.left cut.right l r⟩
    have charge := cut.balance.empty lo hi left l.cursor
    have smaller : rank A c L u j < B := by
      have pos : 0 < M + Deep.price n k none := by rw [Deep.price]; omega
      omega
    have tail := ih smaller (walk.held held) (.seek ready)
    rw [invariant] at tail
    exact tail.prependDry walk dry
  | some i =>
    change Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.Hit h (Deep.linked h s) u j n k i at l
    change Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.Hit h (Deep.linked h t) v j n k i at r
    have saved := l.saved (Deep.rowLink h cut.left)
    have charge := cut.balance.hit lo hi left next.ok.book.left cut.draw saved.1 saved.2
    have hit : MatchCut x A c L u v j n k i :=
      ⟨next,lo,hi,scanRoom left cut.room,cut.draw,path,cut.rest.cursor left right,s,t,
        ⟨cut.both.left,cut.left,l,next.space,next.ok.book.left⟩,
        ⟨cut.both.right,cut.right,r,next.other,next.ok.book.right⟩⟩
    have less : rank A c L u j - 40 < B := by omega
    have tail := matchStep (walk.held held) hit less
    rw [invariant] at tail
    exact tail.prependDry walk dry

theorem NewRow.runBlocks (a' : NewRow x A c L s t j n) (held : Held a b s t)
    (ih : BlockSmaller x h a b (rank A c L s j + suffix n 0))
    (hit : HandleMatchBlocks x h a b (rank A c L s j + suffix n 0)) :
    OwnerBlockRun (SuccessAt x a b) x.h x.p s (blockAllowance c L s) := by
  obtain ⟨u,v,res,go,dry,_,_,l,r⟩ := a'.both.ok.book.fresh x.h x.p a'.deep a'.hi a'.draw a'.left a'.right
  have cut : Scanning x A c L s t j n 0 (rank A c L s j + suffix n 0) :=
    ⟨a'.both,a'.deep,a'.hi,a'.room,a'.draw,a'.spine,a'.rest,a'.left.row,a'.right.row,
      Reserve.freshBalance A c L n a'.zero⟩
  exact cut.runBlocks held ih hit go (by decide) dry l r

theorem Seeking.pausedBlocks (a' : Seeking x A c L s t j) (hi : j < h.count)
    (room : j = 1 ∨ endAt s j < limitAt s j) (deep : 1 < j) (draw : Drawn c j n)
    (seen : k ≤ Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.count n) (l : Paused A s j n k) (r : Paused A t j n k)
    (held : Held a b s t) (ih : BlockSmaller x h a b (rank A c L s j))
    (hit : HandleMatchBlocks x h a b (rank A c L s j)) : OwnerBlockRun (SuccessAt x a b) x.h x.p s (blockAllowance c L s) := by
  have f := a'.both
  obtain ⟨one,two⟩ := f.openAt a'.lo a'.hi room
  obtain ⟨row,ptr⟩ := l.restore f.ok.book.left f.left a'.lo hi draw seen
  obtain ⟨row',ptr'⟩ := r.restore f.ok.book.right f.right a'.lo hi draw seen
  obtain ⟨u,v,res,go,dry,_,_,first,last⟩ := f.ok.book.suspended x.h x.p deep hi draw
    ⟨row,a'.pc,a'.ptr,one,ptr⟩ ⟨row',a'.pc',a'.ptr',two,ptr'⟩
  have cut : Scanning x A c L s t j n k (rank A c L s j) :=
    ⟨f,deep,hi,room.resolve_left (by omega),draw,a'.spine,a'.rest.skip j,row,row',
      Reserve.pausedBalance f.ok.book.left deep hi draw seen l L⟩
  exact cut.runBlocks held ih hit go (by unfold Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.tests; split <;> omega) dry first last

#print axioms Scanning.run
#print axioms NewRow.run
#print axioms Seeking.paused
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
