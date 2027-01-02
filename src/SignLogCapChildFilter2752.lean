import SignLogCapChildRowIndex2752

namespace Alias29.U2752.Signer.Scan.Stores.Owner.Lazy
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopSeek
open Alias29.U2752.SignerLog.Scan.TargetStages.Issue (Prefix ownerStop)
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
end

section
open ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
theorem filteredFirst {α : Type} (p : α → Bool) {xs rest : List α} {y : α}
    (head : xs.filter p = y :: rest) :
    ∃ r, ∃ hr : r < xs.length, xs[r] = y ∧ p y = true ∧
      (∀ i (hi : i < r), p (xs[i]'(lt_trans hi hr)) ≠ true) ∧
      (xs.drop (r+1)).filter p = rest := by
  induction xs with
  | nil => simp at head
  | cons x xs ih =>
    by_cases yes : p x = true
    · rw [List.filter_cons_of_pos yes,List.cons.injEq] at head
      obtain ⟨rfl,rfl⟩ := head
      exact ⟨0,by simp,rfl,yes,fun _ hi => by omega,rfl⟩
    · rw [List.filter_cons_of_neg yes] at head
      obtain ⟨r,hr,e,hit,skip,tail⟩ := ih head
      refine ⟨r+1,by simpa using hr,by simpa using e,hit,?_,?_⟩
      · intro i hi
        cases i with
        | zero => exact yes
        | succ i => simpa using skip i (by omega)
      · simpa only [List.drop_succ_cons] using tail

def sameTag (m : Nat) (x y : RowLabel) : Bool := decide (x.val % m = y.val % m)

structure Tagged (s : MachineState) (j n k m : Nat) (x : RowLabel) (ys : List RowLabel) : Prop where
  length : ys.length = count n-k
  active : (TopSeek.label s (drawn s j n)).toNat = x.val % m
  others : ∀ i (hi : i < ys.length),
    (TopSeek.label s (partner s j n (k+i))).toNat = ys[i].val % m

variable {s : MachineState} {j n k i m r : Nat} {x y : RowLabel} {ys rest : List RowLabel}

theorem Tagged.test (a : Tagged s j n k m x ys) (hi : i < ys.length) :
    equal s j n (k+i) ↔ sameTag m x ys[i] = true := by
  rw [sameTag,decide_eq_true_eq,← a.active,← a.others i hi]
  exact ⟨fun e => congrArg BitVec.toNat e,BitVec.eq_of_toNat_eq⟩

theorem Tagged.hit (a : Tagged s j n k m x ys)
    (head : ys.filter (sameTag m x) = y :: rest) :
    ∃ r, ∃ hr : r < ys.length, ys[r] = y ∧ k+r < count n ∧
      missed s j n k r ∧ equal s j n (k+r) ∧
      (ys.drop (r+1)).filter (sameTag m x) = rest := by
  obtain ⟨r,hr,e,hit,skip,tail⟩ := filteredFirst _ head
  have := a.length
  refine ⟨r,hr,e,by omega,?_,(a.test hr).mpr (by rw [e]; exact hit),tail⟩
  exact fun i hi bad => skip i hi ((a.test (lt_trans hi hr)).mp bad)

theorem Tagged.exhausted (a : Tagged s j n k m x ys)
    (none : ys.filter (sameTag m x) = []) : missed s j n k (count n-k) := by
  intro i hi bad
  have lt : i < ys.length := by rw [a.length]; exact hi
  have mem := List.mem_filter.mpr ⟨List.getElem_mem lt,(a.test lt).mp bad⟩
  rw [none] at mem
  exact List.not_mem_nil mem
end

end Alias29.U2752.Signer.Scan.Stores.Owner.Lazy
