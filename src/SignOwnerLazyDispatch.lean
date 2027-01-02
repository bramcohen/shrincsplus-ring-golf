import SignOwnerLazyScan

/-! The owner partner loop from an arbitrary valid cursor to the first
matching pair or row exhaustion, with exact STEP/CUR updates. -/

namespace Alias29.U2752.Signer.Scan.Stores.Owner.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopSeek
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

variable {h : Height} {s t u : MachineState} {j n k i r : Nat}
open WordMem

def left (s : MachineState) (j n i : Nat) :=
  if n%2 = 0 then drawn s j n else partner s j n i
def right (s : MachineState) (j n i : Nat) :=
  if n%2 = 0 then partner s j n i else drawn s j n

structure Change (s t : MachineState) (j : Nat) : Prop where
  regs : RegsPreserved scratch s t
  ptr : t.getReg .x4 = framePtr j
  mem : ∀ x, x ≠ framePtr j+24 → t.getMem x = s.getMem x

structure Hit (h : Height) (s t : MachineState) (j n k r : Nat) : Prop extends Change s t j where
  bound : k+r < count n
  prior : missed s j n k r
  same : equal s j n (k+r)
  pc : t.pc = loc h.seek 90
  step : word t (framePtr j) 24 = atByte n
  cursor : word t (framePtr j) 28 = partner s j n (k+r+1)
  lo : t.getReg .x17 = left s j n (k+r)
  hi : t.getReg .x18 = right s j n (k+r)

structure Advanced (h : Height) (s t : MachineState) (j n k : Nat) : Prop extends Change s t j where
  prior : missed s j n k (count n-k)
  pc : t.pc = h.seek
  step : word t (framePtr j) 24 = atByte (n+1)
  cursor : word t (framePtr j) 28 = 0

private theorem Loaded.change {v : Word} (a : Loaded h s t j n k) (w : Write t u v) :
    Change s u j :=
  ⟨a.regs.trans w.regs (fun _ h => h) (fun _ h => h),w.frame.trans a.ptr,
    fun x hx => (w.keep x (by rw [stateAddr,a.ptr]; exact hx)).trans (congrFun a.mem x)⟩

private theorem truncate (x : Word) (lt : x.toNat < 2^32) :
    (x.truncate 32).zeroExtend 64 = x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.truncate_eq_setWidth,BitVec.zeroExtend,
    BitVec.toNat_setWidth_of_le (by decide),BitVec.toNat_setWidth,Nat.mod_eq_of_lt lt]

private theorem halves (p : Word) (s : MachineState) :
    word s p 24 = (extractWord32 (s.getMem (p+24)) 0).zeroExtend 64 ∧
    word s p 28 = (extractWord32 (s.getMem (p+24)) 1).zeroExtend 64 := ⟨rfl,rfl⟩

theorem Loaded.hit (a : Loaded h s t j n k) (b : Row s j n k)
    (lt : k+r < count n) (prior : missed s j n k r) (same : equal s j n (k+r)) :
    ∃ u, Steps image t (4*r+9) (4*r+9) u ∧ Hit h s u j n k r := by
  obtain ⟨u,run,pc,w,lo,hi⟩ := h.site.shared.found h.site.matched a.pc
    (by rw [a.ptr]; exact b.span) (a.skip b lt.le prior)
    (a.present b lt) ((a.test r).mpr same)
  have stored := w.stored
  rw [stateAddr,a.ptr,a.slot,← partner_next] at stored
  have before : t.getMem (framePtr j+24) = s.getMem (framePtr j+24) := congrFun a.mem _
  rw [before] at stored
  refine ⟨u,run,a.change w,lt,prior,same,pc,?_,?_,?_,?_⟩
  · rw [(halves _ _).1,stored,(extractWord32_replaceWord32_other _ _).2]
    exact b.index
  · have lim := (b.cursor (i := k+r+1) lt).2
    unfold MEMORY_BYTES at lim
    rw [(halves _ _).2,stored,(extractWord32_replaceWord32_same _ _).2,truncate _ (by omega)]
  · rw [a.side,a.slot,a.draw] at lo
    rw [lo,left]
    rcases show n%2 = 0 ∨ n%2 = 1 by omega with hn|hn <;> rw [hn] <;> rfl
  · rw [a.side,a.slot,a.draw] at hi
    rw [hi,right]
    rcases show n%2 = 0 ∨ n%2 = 1 by omega with hn|hn <;> rw [hn] <;> rfl

theorem Loaded.advance (a : Loaded h s t j n k) (b : Row s j n k)
    (prior : missed s j n k (count n-k)) :
    ∃ u, Steps image t (4*(count n-k)+5) (4*(count n-k)+5) u ∧ Advanced h s u j n k := by
  have endAt : k+(count n-k) = count n := Nat.add_sub_of_le b.seen
  obtain ⟨u,run,pc,w,_⟩ := h.site.shared.exhausted_range a.pc (by rw [a.ptr]; exact b.span)
    (a.skip b endAt.le prior) (by rw [a.slot,a.stop,endAt]; simp [BitVec.ult])
  have stored := w.stored
  rw [incWord,stateAddr,a.ptr,a.step,show atByte n+1 = atByte (n+1) from bv_ofNat_add _ _] at stored
  refine ⟨u,run,a.change w,prior,pc,?_,?_⟩
  · have := b.small
    rw [(halves _ _).1,stored,(extractWord32_replaceWord32_other _ _).2,
      (extractWord32_replaceWord32_same _ _).1,truncate _ (by
        rw [atByte,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
        omega)]
  · rw [(halves _ _).2,stored,(extractWord32_replaceWord32_same _ _).2]
    rfl

def Result (h : Height) (s t : MachineState) (j n k cost : Nat) :=
  (cost = 4*(count n-k)+5 ∧ Advanced h s t j n k) ∨
    ∃ r, cost = 4*r+9 ∧ Hit h s t j n k r

theorem AtRow.dispatch (a : AtRow h s t j n k) (b : Row s j n k) :
    ∃ u c, Steps image t (10+c) (10+c) u ∧ Result h s u j n k c := by
  classical
  obtain ⟨v,load,row⟩ := a.load b
  by_cases hit : ∃ r, k+r < count n ∧ equal s j n (k+r)
  · let r := Nat.find hit
    obtain ⟨lt,same⟩ := Nat.find_spec hit
    have prior : missed s j n k r :=
      fun i hi e => Nat.find_min hit hi ⟨by unfold r at hi; omega,e⟩
    obtain ⟨u,run,out⟩ := row.hit b lt prior same
    exact ⟨_,_,load.trans run,.inr ⟨r,rfl,out⟩⟩
  · have prior : missed s j n k (count n-k) :=
      fun i hi e => hit ⟨i,by omega,e⟩
    obtain ⟨u,run,out⟩ := row.advance b prior
    exact ⟨_,_,load.trans run,.inl ⟨rfl,out⟩⟩

theorem Row.resume (b : Row s j n 0) (pc : s.pc = loc h.seek 18)
    (child : s.getReg .x4 = framePtr (source j n))
    (link : word s (framePtr (source j n)) 20 = framePtr j) :
    ∃ u c, Steps image s (16+c) (16+c) u ∧ Result h s u j n 0 c := by
  obtain ⟨t,enter,a⟩ := b.returning pc child link
  obtain ⟨u,c,run,out⟩ := a.dispatch b
  refine ⟨u,c,?_,out⟩
  rw [show 16+c = 6+(10+c) by omega]
  exact enter.trans run

theorem Row.restart (b : Row s j n k) (pc : s.pc = h.seek)
    (ptr : s.getReg .x4 = framePtr j) (room : openAt s j)
    (saved : word s (framePtr j) 28 = partner s j n k) :
    ∃ u c, Steps image s (tests j+19+c) (tests j+19+c) u ∧ Result h s u j n k c := by
  obtain ⟨t,enter,a⟩ := b.pending pc ptr room saved
  obtain ⟨u,c,run,out⟩ := a.dispatch b
  refine ⟨u,c,?_,out⟩
  rw [show tests j+19+c = tests j+9+(10+c) by omega]
  exact enter.trans run

end Alias29.U2752.Signer.Scan.Stores.Owner.Lazy
