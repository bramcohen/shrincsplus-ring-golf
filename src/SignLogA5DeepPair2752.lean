import SignLogA5DeepLoop2752
import SignLogA5DeepLoad2752

namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Deep
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height framePtr)
open TopSeek
set_option maxRecDepth 26000
set_option maxHeartbeats 2800000

section
open Stores (atByte)
variable {h : Height} {s t u v : MachineState} {j n k i r : Nat}

open WordMem
open Stores.Owner.Lazy (Loaded AtRow count equal missed partner partner_next Hit Advanced Change
  left right openAt tests)


private theorem changeOf {v : Word} (a : Loaded h s t j n k) (w : Write t u v) :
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

theorem hitRun (a : Loaded h s t j n k) (b : Stores.Owner.Lazy.Row s j n k)
    (lt : k+r < count n) (prior : missed s j n k r) (same : equal s j n (k+r)) :
    ∃ u, Steps image t (4*r+9) (4*r+9) u ∧ Hit h s u j n k r := by
  obtain ⟨u,run,pc,w,lo,hi⟩ := foundRun (h := h) a.pc
    (by rw [a.ptr]; exact b.span) (a.skip b lt.le prior)
    (a.present b lt) ((a.test r).mpr same)
  have stored := w.stored
  rw [stateAddr,a.ptr,a.slot,← partner_next] at stored
  have before : t.getMem (framePtr j+24) = s.getMem (framePtr j+24) := congrFun a.mem _
  rw [before] at stored
  refine ⟨u,run,changeOf a w,lt,prior,same,pc,?_,?_,?_,?_⟩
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

theorem advanceLoaded (a : Loaded h s t j n k) (b : Stores.Owner.Lazy.Row s j n k)
    (prior : missed s j n k (count n-k)) :
    ∃ u, Steps image t (4*(count n-k)+5) (4*(count n-k)+5) u ∧ Advanced h s u j n k := by
  have endAt : k+(count n-k) = count n := Nat.add_sub_of_le b.seen
  obtain ⟨u,run,pc,w,_⟩ := endRun (h := h) a.pc (by rw [a.ptr]; exact b.span)
    (a.skip b endAt.le prior) (by rw [a.slot,a.stop,endAt]; simp [BitVec.ult])
  have stored := w.stored
  rw [incWord,stateAddr,a.ptr,a.step,show atByte n+1 = atByte (n+1) from bv_ofNat_add _ _] at stored
  refine ⟨u,run,changeOf a w,prior,pc,?_,?_⟩
  · have := b.small
    rw [(halves _ _).1,stored,(extractWord32_replaceWord32_other _ _).2,
      (extractWord32_replaceWord32_same _ _).1,truncate _ (by
        rw [atByte,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
        omega)]
  · rw [(halves _ _).2,stored,(extractWord32_replaceWord32_same _ _).2]
    rfl

theorem pending (a : Stores.Owner.Lazy.Row s j n k) (pc : s.pc = h.seek)
    (ptr : s.getReg .x4 = framePtr j) (room : openAt s j)
    (saved : word s (framePtr j) 28 = partner s j n k) :
    ∃ t, Steps image s (tests j+9) (tests j+9) t ∧ AtRow h s t j n k := by
  obtain ⟨t,run,next,keep,node,dr,other,step,bit,cur⟩ := First.parentJoin (h := h) a.toParent pc ptr room
  have pending : TopSeek.live s = true := by
    rw [TopSeek.live,field,ptr,saved]
    apply bne_iff_ne.mpr
    intro eq
    have := (a.cursor a.seen).1
    rw [eq] at this
    exact absurd this (by decide)
  rw [joinCost,pending,if_pos rfl] at run
  rw [joinPC,pending,if_pos rfl] at next
  rw [pending,if_pos rfl] at node
  exact ⟨_,run,keep,next,node,dr,other,step,bit,cur.trans saved⟩

def Plan (s : MachineState) (j n k : ℕ) (r : Option ℕ) : Prop :=
  match r with
  | none => missed s j n k (count n-k)
  | some i => k+i < count n ∧ missed s j n k i ∧ equal s j n (k+i)

def price (n k : ℕ) : Option ℕ → ℕ
  | none => 4*(count n-k)+5
  | some i => 4*i+9

def Outcome (h : Height) (s t : MachineState) (j n k : ℕ) : Option ℕ → Prop
  | none => Advanced h (linked h s) t j n k
  | some i => Hit h (linked h s) t j n k i

theorem choose (s : MachineState) (j n k : ℕ) : ∃ p, Plan s j n k p := by
  classical
  by_cases hit : ∃ r, k+r < count n ∧ equal s j n (k+r)
  · let r := Nat.find hit
    obtain ⟨lt,same⟩ := Nat.find_spec hit
    exact ⟨some r,lt,fun i hi e => Nat.find_min hit hi ⟨by unfold r at hi; omega,e⟩,same⟩
  · exact ⟨none,fun i hi e => hit ⟨i,by omega,e⟩⟩

variable {p : Option ℕ}

theorem dispatch (a : AtRow h s t j n k) (b : Stores.Owner.Lazy.Row s j n k) (deep : 1 < j)
    (plan : Plan s j n k p) :
    ∃ u, Steps image t (13+price n k p) (13+price n k p) u ∧ Outcome h s u j n k p := by
  obtain ⟨v,go,load⟩ := loadRun a b deep
  cases p with
  | none =>
    obtain ⟨u,run,out⟩ := advanceLoaded load (rowLink h b) plan
    exact ⟨u,go.trans run,out⟩
  | some i =>
    change k+i < count n ∧ missed s j n k i ∧ equal s j n (k+i) at plan
    obtain ⟨u,run,out⟩ := hitRun (r := i) load (rowLink h b) plan.1 plan.2.1 plan.2.2
    exact ⟨u,go.trans run,out⟩

theorem fresh (b : Stores.Owner.Lazy.Row s j n 0) (deep : 1 < j) (pc : s.pc = loc h.seek 18)
    (child : s.getReg .x4 = framePtr (Stores.Owner.Lazy.source j n))
    (link : word s (framePtr (Stores.Owner.Lazy.source j n)) 20 = framePtr j)
    (plan : Plan s j n 0 p) :
    ∃ u, Steps image s (19+price n 0 p) (19+price n 0 p) u ∧ Outcome h s u j n 0 p := by
  obtain ⟨t,enter,a⟩ := returning b.toParent pc child link
  obtain ⟨u,run,out⟩ := dispatch a b deep plan
  have eq : 6+(13+price n 0 p) = 19+price n 0 p := by omega
  exact ⟨u,(enter.trans run).of_eq eq eq,out⟩

theorem suspended (b : Stores.Owner.Lazy.Row s j n k) (deep : 1 < j) (pc : s.pc = h.seek)
    (ptr : s.getReg .x4 = framePtr j) (room : openAt s j)
    (saved : word s (framePtr j) 28 = partner s j n k)
    (plan : Plan s j n k p) :
    ∃ u, Steps image s (tests j+22+price n k p) (tests j+22+price n k p) u ∧
      Outcome h s u j n k p := by
  obtain ⟨t,enter,a⟩ := pending (h := h) b pc ptr room saved
  obtain ⟨u,run,out⟩ := dispatch a b deep plan
  have eq : tests j+9+(13+price n k p) = tests j+22+price n k p := by omega
  exact ⟨u,(enter.trans run).of_eq eq eq,out⟩
end

section
variable {h : Height} {s t u v : MachineState} {j n k i r : Nat}

open Stores.Owner.Heap (Active)
open Uniform2752.Digest (Place)
open Stores.Owner.Lazy (count equal missed)
variable {p : Option ℕ} {c : ℕ → ℕ}

def Agree (s t : MachineState) (j n k : ℕ) :=
  ∀ i, k+i < count n → (equal s j n (k+i) ↔ equal t j n (k+i))

theorem Plan.move (a : Plan s j n k p) (eq : Agree s t j n k) : Plan t j n k p := by
  cases p with
  | none =>
    change missed s j n k (count n-k) at a
    exact fun i hi same => a i hi ((eq i (by omega)).mpr same)
  | some r =>
    change k+r < count n ∧ missed s j n k r ∧ equal s j n (k+r) at a
    have := a.1
    exact ⟨a.1,fun i hi same => a.2.1 i hi ((eq i (by omega)).mpr same),(eq r a.1).mp a.2.2⟩

theorem Outcome.change (a : Outcome h s u j n k p) : Stores.Owner.Lazy.Change (linked h s) u j := by
  cases p with
  | none => exact (show Stores.Owner.Lazy.Advanced h (linked h s) u j n k from a).toChange
  | some i => exact (show Stores.Owner.Lazy.Hit h (linked h s) u j n k i from a).toChange

theorem Outcome.active (a : Outcome h s u j n k p) (inv : Active h s c)
    (lo : 1 ≤ j) (hi : j < h.count) : Active h u c := by
  have base : Active h (linked h s) c :=
    ⟨inv.toInventory.kept rfl,inv.base,inv.root,inv.pass,
      inv.ports.mode,inv.ports.src,inv.ports.bytes,inv.ports.dst,inv.ports.radix⟩
  exact base.changed lo (by omega) a.change

theorem Outcome.stable (a : Outcome h s u j n k p) (hi : j < 128) : StableWords s u := by
  have same (x : Word) (hx : x.toNat < 0x101000 ∨ 0x103000 ≤ x.toNat) :
      u.getMem x = s.getMem x := a.change.outside hi x hx
  exact ⟨fun x hx => same x (by unfold LogCap.OwnerPass.ownerRegion at hx; omega),
    same _ (by decide),same _ (by decide),same _ (by decide)⟩

theorem Outcome.result (a : Outcome h s u j n k p) :
    Stores.Owner.Lazy.Result h (linked h s) u j n k (price n k p) := by
  cases p with
  | none => exact .inl ⟨rfl,a⟩
  | some i => exact .inr ⟨i,rfl,a⟩

theorem Outcome.dest (a : Outcome h s u j n k p) :
    u.pc = if p.isSome then loc h.seek 90 else h.seek := by
  cases p with
  | none => exact (show Stores.Owner.Lazy.Advanced h (linked h s) u j n k from a).pc
  | some i => exact (show Stores.Owner.Lazy.Hit h (linked h s) u j n k i from a).pc

theorem pair (q : Hash) (d : Place) {len : ℕ} (hi : j < 128)
    (l : Steps image s len len u) (r : Steps image t len len v)
    (x : Outcome h s u j n k p) (y : Outcome h t v j n k p) :
    OwnerWalk q d s t u v len := by
  refine OwnerWalk.ordinary q d (x.stable hi) (y.stable hi) l r le_rfl le_rfl ?_
    (y.dest.trans x.dest.symm)
  rw [x.dest]
  split <;> cases h <;> decide

structure Ready (h : Height) (s : MachineState) (j n : ℕ) : Prop where
  row : Stores.Owner.Lazy.Row s j n 0
  pc : s.pc = loc h.seek 18
  child : s.getReg .x4 = framePtr (Stores.Owner.Lazy.source j n)
  link : word s (framePtr (Stores.Owner.Lazy.source j n)) 20 = framePtr j

theorem freshPair (q : Hash) (d : Place) (l : Ready h s j n) (r : Ready h t j n)
    (deep : 1 < j) (same : Agree s t j n 0) :
    ∃ u v p, OwnerWalk q d s t u v (19+price n 0 p) ∧ Plan s j n 0 p ∧
      Outcome h s u j n 0 p ∧ Outcome h t v j n 0 p := by
  obtain ⟨p,plan⟩ := choose s j n 0
  obtain ⟨u,a,x⟩ := fresh l.row deep l.pc l.child l.link plan
  obtain ⟨v,b,y⟩ := fresh r.row deep r.pc r.child r.link (plan.move same)
  exact ⟨u,v,p,pair q d (by have := l.row.high; omega) a b x y,plan,x,y⟩

structure Pending (h : Height) (s : MachineState) (j n k : ℕ) : Prop where
  row : Stores.Owner.Lazy.Row s j n k
  pc : s.pc = h.seek
  ptr : s.getReg .x4 = framePtr j
  room : Stores.Owner.Lazy.openAt s j
  saved : word s (framePtr j) 28 = Stores.Owner.Lazy.partner s j n k

theorem pendingPair (q : Hash) (d : Place) (l : Pending h s j n k) (r : Pending h t j n k)
    (deep : 1 < j) (same : Agree s t j n k) :
    ∃ u v p, OwnerWalk q d s t u v (Stores.Owner.Lazy.tests j+22+price n k p) ∧ Plan s j n k p ∧
      Outcome h s u j n k p ∧ Outcome h t v j n k p := by
  obtain ⟨p,plan⟩ := choose s j n k
  obtain ⟨u,a,x⟩ := suspended l.row deep l.pc l.ptr l.room l.saved plan
  obtain ⟨v,b,y⟩ := suspended r.row deep r.pc r.ptr r.room r.saved (plan.move same)
  exact ⟨u,v,p,pair q d (by have := l.row.high; omega) a b x y,plan,x,y⟩
end

#print axioms pendingPair
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Deep
