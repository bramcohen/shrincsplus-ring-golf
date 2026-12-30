import SignLogCapChildRowIndex2752

/-! See docs/reduction/SignLogCapChildInsert2752.md, "One recursive extension".
The row facts are those of SignOwnerLazyEntry, with the owner prefix
on the installed image. -/
namespace Alias29.U2752.Signer.Scan.Stores.Owner.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopSeek
open Alias29.U2752.SignerLog.Scan.TargetStages.Issue (Prefix ownerStop)
open Alias29.U2752.SignerLog.Scan.PathWindow.OwnerPair (reloadParent enter selectChild)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

open Alias29.U2752.LogHeads.Bucket.Site (Pool ChildReady ControlMemory Fixed)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert
open WordMem

variable {l : OwnerOffer.Tree} {s t u entry : MachineState} {j n k i r : Nat}
  {P : Word → Prop}

private theorem logTruncate (x : Word) (lt : x.toNat < 2^32) :
    (x.truncate 32).zeroExtend 64 = x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.truncate_eq_setWidth,BitVec.zeroExtend,
    BitVec.toNat_setWidth_of_le (by decide),BitVec.toNat_setWidth,Nat.mod_eq_of_lt lt]

private theorem logHalves (p : Word) (s : MachineState) :
    word s p 24 = (extractWord32 (s.getMem (p+24)) 0).zeroExtend 64 ∧
    word s p 28 = (extractWord32 (s.getMem (p+24)) 1).zeroExtend 64 := ⟨rfl,rfl⟩

theorem AtRow.logBounds (a : AtRow (siteHeight l) s t j n k) (b : Row s j n k) :
    0x101000 ≤ (t.getReg .x4).toNat ∧ (t.getReg .x4).toNat < 0x103000 := by
  have hi := b.high
  rw [a.ptr,frame_nat (by omega)]
  omega

theorem AtRow.logMiss (a : AtRow (siteHeight l) s t j n k) (b : Row s j n k)
    (h : Hash) (deep : 1 < j) (prior : missed s j n k (count n-k)) :
    ∃ u, Prefix SignerLog.image h ownerStop t u (4*(count n-k)+18) ∧ u.pc = l.seek ∧
      RowWrite t u (incWord t) ∧ word u (framePtr j) 24 = atByte (n+1) ∧
      word u (framePtr j) 28 = 0 := by
  have endAt : k+(count n-k) = count n := Nat.add_sub_of_le b.seen
  obtain ⟨u,run,pc,w,_⟩ := (a.logStart b deep).miss h
    (a.logSkip b endAt.le prior) (by rw [a.logSlot,a.logStop b,endAt]; simp [BitVec.ult])
  have stored := w.stored
  rw [incWord,stateAddr,a.ptr,a.step,show atByte n+1 = atByte (n+1) from bv_ofNat_add _ _] at stored
  refine ⟨u,run,pc,w,?_,?_⟩
  · have := b.small
    rw [(logHalves _ _).1,stored,(extractWord32_replaceWord32_other _ _).2,
      (extractWord32_replaceWord32_same _ _).1,logTruncate _ (by
        rw [atByte,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
        omega)]
  · rw [(logHalves _ _).2,stored,(extractWord32_replaceWord32_same _ _).2]
    rfl

theorem AtRow.logHit (a : AtRow (siteHeight l) s t j n k) (b : Row s j n k)
    (h : Hash) (deep : 1 < j) (lt : k+r < count n)
    (prior : missed s j n k r) (same : equal s j n (k+r))
    (pool : Pool P) (ready : ChildReady s) (fr : Frozen entry s) (cache : CacheOK h entry s)
    (draw : Held P s i (drawn s j n)) (other : Held P s i (partner s j n (k+r))) :
    ∃ u, Prefix SignerLog.image h ownerStop t u (4*r+22) ∧ u.pc = loc l.seek 90 ∧
      u.getReg .x4 = framePtr j ∧ word u (framePtr j) 24 = atByte n ∧
      word u (framePtr j) 28 = partner s j n (k+r+1) ∧
      ChildReady u ∧ Frozen entry u ∧ CacheOK h entry u ∧ ControlMemory s u ∧
      Held P u i (u.getReg .x17) ∧ Held P u i (u.getReg .x18) ∧
      u.getReg .x17 = (if n%2 = 0 then drawn s j n else partner s j n (k+r)) ∧
      u.getReg .x18 = (if n%2 = 0 then partner s j n (k+r) else drawn s j n) ∧
      (∀ z, z ≠ framePtr j+24 → u.getMem z = s.getMem z) ∧
      RegsPreserved (.x1 :: TopSeek.scratch) s u := by
  have mem (z : Word) : t.getMem z = s.getMem z := congrFun a.mem z
  have fixed : Alias29.U2752.LogHeads.Bucket.Site.Fixed s t := fun z _ => mem z
  have trees := fixed.framePool pool
  have rt : ChildReady t := by
    apply readyStep ready _ (fun z _ => mem z)
    intro x hx
    exact a.regs x (fun bad => hx (List.mem_cons_of_mem _ bad))
  have ft : Frozen entry t := fun z hz => (mem z).trans (fr z hz)
  have bounds := a.logBounds b
  obtain ⟨u,run,pc,w,ru,fu,cu,ctrl,leftTree,rightTree,lo,hi⟩ :=
    (a.logStart b deep).hitHeld h (a.logSkip b lt.le prior) (a.logAvailable b lt)
      ((a.logTest b r).mpr same) bounds.1 bounds.2 pool rt ft ((frameSilent trees).cache cache)
      (by rw [a.logDraw b]; exact frameHeld trees draw)
      (by rw [a.logSlot]; exact frameHeld trees other)
  have stored := w.stored
  rw [stateAddr,a.ptr,a.logSlot,← partner_next,mem] at stored
  refine ⟨u,run,pc,w.frame.trans a.ptr,?_,?_,ru,fu,cu,
    fun z hz => (ctrl z hz).trans (mem z),leftTree,rightTree,?_,?_,?_,?_⟩
  · rw [(logHalves _ _).1,stored,(extractWord32_replaceWord32_other _ _).2]
    exact b.index
  · have lim := (b.cursor (i := k+r+1) lt).2
    unfold MEMORY_BYTES at lim
    rw [(logHalves _ _).2,stored,(extractWord32_replaceWord32_same _ _).2,logTruncate _ (by omega)]
  · rw [lo,a.side,a.logSlot,a.logDraw b]
    rcases show n%2 = 0 ∨ n%2 = 1 by omega with hn|hn <;> rw [hn] <;> rfl
  · rw [hi,a.side,a.logSlot,a.logDraw b]
    rcases show n%2 = 0 ∨ n%2 = 1 by omega with hn|hn <;> rw [hn] <;> rfl
  · intro z hz
    exact (w.keep z (by rw [stateAddr,a.ptr]; exact hz)).trans (mem z)
  · intro z hz
    exact (w.regs z hz).trans (a.regs z (fun bad => hz (List.mem_cons_of_mem _ bad)))

end Alias29.U2752.Signer.Scan.Stores.Owner.Lazy
