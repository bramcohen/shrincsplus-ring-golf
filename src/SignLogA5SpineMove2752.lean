import SignLogA5IndexedSave2752
import SignLogA5OwnerRank2752

namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open WordMem
open Uniform2752.Digest (Place)
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

section
open ShrincsGolf.Riscv RiscvZkvm.Rv64
open Stores.Owner (Height)
open Stores.Owner.Heap (endAt limitAt Drawn)
open Cache (Slot)
open Attached.Route (height)
variable {h : Height} {s t u v : MachineState} {j i k n : ℕ} {p : Place}

open Alias29.U2752.LogCap.OwnerPass (credit)
open Alias29.U2752.LogHeads.Append (Accept loaded Outcome clobber)
open Stores.Owner.LogRows (appending)
open Stores.Owner.Heap (Active)
open OwnerMatched (request)
variable {A c : ℕ → ℕ} {a : BitVec 256} {b d e g : MachineState}
  {q : Word} {xs : List Word} {L : Finset (Slot h)} {r : ℕ} {x : Paid}

structure Control (x : Paid) (s : MachineState) : Prop where
  ctrl : s.getReg .x3 = 0x100000
  link : s.getMem 0x100000 = x.caller.link

theorem Pending.miss (f : Pending h A c j b s a) (eq : h = height x.p)
    (ctrl : Control x b) (before : Active h b c) (helper : HeapOnly s u)
    (out : Outcome (Alias29.U2752.LogHeads.Append.loaded (appending h s)) u q xs 256) (pc : u.pc = h.miss) :
    MissSite x.caller u := by
  have reg : u.getReg .x3 = s.getReg .x3 := out.regs .x3 (by unfold clobber; decide)
  have sp : u.getReg .x2 = s.getReg .x2 := out.regs .x2 (by unfold clobber; decide)
  exact ⟨pc.trans (by rw [eq]; exact x.missPC),
    reg.trans ((f.regs _ (by decide)).trans ctrl.ctrl),
    (helper _ (by decide)).trans ((f.safe _ (by decide)).trans ctrl.link),
    sp.trans (f.active before).base⟩

theorem IndexedRow.control (row : IndexedRow h A c b u j n k) (ctrl : Control x b) :
    Control x u := ⟨row.ctrl.trans ctrl.ctrl,row.link.trans ctrl.link⟩

theorem Context.indexed {P : MachineState → Prop} {B : ℕ} (ctx : Context h x.p s t) (eq : h = height x.p)
    (ok : Sound A c L s t) (heads : HeadRoom s) (dir : Directory A c s t)
    (l : MatchedRow h A c b s j n k r) (m : MatchedRow h A c d t j n k r)
    (child : j = 2 ∨ j = 3) (draw : Drawn c j n)
    (room : endAt s j < limitAt s j) (same : t.getReg .x26 = s.getReg .x26)
    (one : Control x s) (two : Control x t) (keep : Held e g s t) (enough : 4 ≤ B)
    (next : ∀ {u v}, Held e g u v → Control x u → Control x v →
      Stores.OwnerOffer.count u = Stores.OwnerOffer.count s →
      (∃ stage q val, Pending h A c j s stage (x.h (request s)) ∧
        Terminal h A c stage j q ∧ Linked h stage u j q val) →
      IndexedPair h A c L x.p s t u v j n (k+r+1) →
      pairBudgetFor P x.h x.p u v (B+credit u) (B+credit v)) :
    pairBudgetFor P x.h x.p s t (B+2613+credit s) (B+2613+credit t) := by
  obtain ⟨i,o,enter,st⟩ := ctx.childPair ok x.h l m child draw room same
  have tables := dir.pending ctx.desc st l.space m.space
  obtain ⟨items,ends,table,live,keys⟩ := tables j child
  have head := headUpdate heads st.left.unchanged
  obtain ⟨u,v,walk,lu,rv,out,yes,no⟩ := headWrite x.h x.p head st.sound.book.frames child
    st.first st.second st.low st.high (st.context.desc.head child) st.left.roomAfter table
    (fun i y hy => (live i y hy).index st.sound.book.left child)
  suffices tail : pairBudgetFor P x.h x.p u v (B+3+credit u) (B+3+credit v) from
    by rw [show B+2613 = B+3+2568+42 by omega]; exact enter.prepend (walk.prepend tail)
  by_cases accept : Accept i (items (childTag (x.h (request s)))) 256
  · obtain ⟨pc,changed⟩ := yes accept
    obtain ⟨save,⟨q',val,term,link⟩,pair⟩ := st.accepted x.h l m draw head tables table live keys lu rv out accept pc changed
    exact save.prepend (next (save.held (walk.held (enter.held keep)))
      (pair.left.control one) (pair.right.control two)
      (save.left.quiet.number.trans (walk.left.quiet.number.trans enter.left.quiet.number))
      ⟨_,q',val,st.left,term,link⟩ pair)
  · have size : 3 < h.count := by cases h <;> decide
    have pc := (no accept).1
    exact heapMiss x.h x.p (st.left.miss eq one (l.active (by omega)) lu out.left pc)
      (st.right.miss eq two (m.active (by omega)) rv out.right (out.pc.trans pc))
      (by omega) (by omega)
end

section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Stores.Owner (Height framePtr)
open Stores.Owner.Heap (bump Drawn)
open Cache (Slot)
open Signer.OwnerTip (w)
open TopSeek (word)
variable {h : Height} {s t u v : MachineState} {j i k n : ℕ} {p : Place}

open Stores.Owner.Heap (Active Waiting)
open Stores.Owner.Lazy (peer count partner)
variable {A c e : ℕ → ℕ}

structure Paused (A : ℕ → ℕ) (s : MachineState) (j n k : ℕ) : Prop where
  step : (word s (framePtr j) 24).toNat = n
  cursor : word s (framePtr j) 28 = w (A (peer j n)+32*k)

inductive Rest (A c : ℕ → ℕ) (s t : MachineState) (j : ℕ) : Prop where
  | idle {n : ℕ} (l : Waiting s c j n) (r : Waiting t c j n)
  | paused {n k : ℕ} (deep : 1 < j) (draw : Drawn c j n) (seen : k ≤ count n)
      (l : Paused A s j n k) (r : Paused A t j n k)

def Resting (h : Height) (A c : ℕ → ℕ) (s t : MachineState) (exceptNode : ℕ) :=
  ∀ i, 1 ≤ i → i < h.count → i ≠ exceptNode → Rest A c s t i

theorem partnerAddr (l : Layout h A c s) (lo : 1 ≤ j) (hi : j < h.count)
    (draw : Drawn c j n) (seen : k ≤ count n) :
    partner s j n k = w (A (peer j n)+32*k) := by
  have lt : k ≤ c (peer j n) := by rw [draw.otherCount]; exact seen
  exact l.address (by unfold peer; omega) (by unfold peer; omega) lt

theorem Paused.restore (a : Paused A s j n k) (l : Layout h A c s)
    (active : Active h s c) (lo : 1 ≤ j) (hi : j < h.count)
    (draw : Drawn c j n) (seen : k ≤ count n) :
    Stores.Owner.Lazy.Row s j n k ∧ word s (framePtr j) 28 = partner s j n k :=
  ⟨active.row lo hi a.step draw.available seen,
    a.cursor.trans (partnerAddr l lo hi draw seen).symm⟩

theorem pauseRow (l : Layout h A c s) (hi : j < h.count) (draw : Drawn c j n)
    (row : Stores.Owner.Lazy.Row s j n k) (saved : word s (framePtr j) 28 = partner s j n k) :
    Paused A s j n k :=
  ⟨row.step,saved.trans (partnerAddr l row.low hi draw row.seen)⟩

theorem Resting.fill (r : Resting h A c s t j) (a : Rest A c s t j) :
    Resting h A c s t 0 := by
  intro i lo hi _
  by_cases eq : i = j
  · subst i; exact a
  exact r i lo hi eq

theorem IndexedPair.rest {L : Finset (Slot h)} (f : IndexedPair h A c L p s t u v j n k)
    (child : j = 2 ∨ j = 3) (draw : Drawn c j n) :
    Rest A (bump c j 1) u v j := by
  have size : 3 < h.count := by cases h <;> decide
  have hi : j < h.count := by omega
  have next := drawnBump (by omega : 1 < j) draw
  exact .paused (by omega) next f.left.row.seen
    (pauseRow f.sound.book.left hi next f.left.row f.left.saved)
    (pauseRow f.sound.book.right hi next f.right.row f.right.saved)
end

section
open ShrincsGolf.Riscv RiscvZkvm.Rv64
open Stores.Owner (Height framePtr)
open Stores.Owner.Heap (Update bump endAt limitAt)
open TopSeek (word)
variable {h : Height} {s t u v : MachineState} {j i k n : ℕ} {p : Place}

open Stores.Owner.Heap (Waiting)
open Stores.Owner.Lazy (source peer)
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
end

section
open ShrincsGolf.Riscv RiscvZkvm.Rv64
open Stores.Owner (Height)
open Stores.Owner.Heap (Update bump endAt limitAt)
open Stores.Owner.Heap (width)
variable {h : Height} {s t u v : MachineState} {j i k n : ℕ} {p : Place}

open Stores.Owner.Heap (Waiting)
open Stores.Owner.Lazy (source count)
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
end

section
open ShrincsGolf.Riscv RiscvZkvm.Rv64
open Stores.Owner (Height framePtr)
open Stores.Owner.Heap (Update bump endAt limitAt Drawn)
open Cache (Slot)
open Stores.Owner.Heap (width)
open TopSeek (word)
variable {h : Height} {s t u v : MachineState} {j i k n : ℕ} {p : Place}

open Stores.Owner.Heap (Active)
open Stores.Owner.Lazy (source count)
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
end

section
open ShrincsGolf.Riscv RiscvZkvm.Rv64
open Stores.Owner (Height framePtr)
open Stores.Owner.Heap (Update endAt Drawn)
open Stores.Owner.LogRows (OffCursor)
open Stores.Owner.Heap (width)
open TopSeek (word)
variable {h : Height} {s t u v : MachineState} {j i k n : ℕ} {p : Place}

variable {A c e : ℕ → ℕ}

theorem cursorUpdate (hi : j < 128)
    (mem : ∀ z, z ≠ framePtr j+24 → u.getMem z = s.getMem z) : Update s u j 0 := by
  have ne : framePtr j ≠ framePtr j+24 := by
    intro eq
  refine ⟨hi,?_,?_,fun z _ _ _ diff => mem z diff⟩
  · rw [TopSeek.first,TopSeek.first,mem _ ne]
  · rw [endAt,endAt,word,word,show alignToDword (BitVec.ofNat 64 4) = 0 from rfl,
      BitVec.add_zero,mem _ ne,Nat.mul_zero,Nat.add_zero]

theorem scanUpdate (hi : j < 128) (l : Stores.Owner.Lazy.Change (Deep.linked h s) u j) :
    Update s u j 0 := cursorUpdate hi l.mem

theorem offUpdate (l : OffCursor s u) : Update s u 1 0 := cursorUpdate (by decide) l

theorem Across.zero (l : Update s u j 0) (r : Update t v j 0)
    (hi : i < 128) (ne : i ≠ j) : Across c c s t u v i := by
  refine ⟨l.untouched hi (Ne.symm ne),r.untouched hi (Ne.symm ne),?_,
    congrArg BitVec.toNat (l.field hi 8 (.inl rfl)),rfl,rfl⟩
  rw [l.length hi]
  simp

theorem Resting.cursor (a : Resting h A c s t j) (l : Update s u j 0) (r : Update t v j 0) :
    Resting h A c u v j := by
  have := width h
  exact a.move (fun i lo hi ne => Across.zero l r (by omega) ne)

theorem Spine.cursor (a : Spine h c s t j) (l : Update s u j 0) (r : Update t v j 0) :
    Spine h c u v j := by
  have := width h
  exact a.move (fun i lo hi lt => Across.zero l r (by omega) (by omega))

theorem Resting.off (a : Resting h A c s t 1) (l : OffCursor s u) (r : OffCursor t v) :
    Resting h A c u v 1 :=
  a.cursor (offUpdate l) (offUpdate r)

theorem Resting.exhausted (a : Resting h A c s t j) (draw : Drawn c j n)
    (l : Stores.Owner.Lazy.Row s j n k) (r : Stores.Owner.Lazy.Row t j n k)
    (one : Stores.Owner.Lazy.Advanced h (Deep.linked h s) u j n k)
    (two : Stores.Owner.Lazy.Advanced h (Deep.linked h t) v j n k) : Resting h A c u v 0 := by
  have hi : j < 128 := by have := l.high; omega
  exact (a.cursor (scanUpdate hi one.toChange) (scanUpdate hi two.toChange)).fill
    (.idle (draw.advance one (Deep.rowLink h l)) (draw.advance two (Deep.rowLink h r)))
end

#print axioms Resting.exhausted
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
