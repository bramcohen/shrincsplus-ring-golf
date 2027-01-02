import SignLogHT3WalkLiveEvent2752
import SignLogHT3WalkDraw2752
import SignLogHT3JoinMem2752
import SignLogHT3WalkMatchInsert2752
import SignLogHT3BatchTipEvent2752
import SignLogHT3JoinRead2752
import SignLogHT3JoinOk2752
namespace Alias29.U2752.SignerLog.HT3Walk
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopSeek (loc label Span Kept word)

variable {im : Image} {b : Word} {s : MachineState} {j : Nat}

theorem fresh_dispatch (code : CodeAt im b TopSeek.code) (pc : s.pc = b)
    (ptr : s.getReg .x4 = frame j) (nr : frame j ≠ s.getReg .x6) (hj : j < 2^30)
    (span : Span (frame j) 64)
    (space : (word s (frame j) 4).ult (word s (frame j) 8) = true)
    (left : word s (frame j) 16 = frame (2*j)) (cursor : word s (frame j) 28 = 0)
    (mode : s.getReg .x7 ≠ 0) :
    ∃ t, Steps im s 16 16 t ∧ t.pc = loc b 55 ∧ Kept s t ∧ t.getReg .x4 = frame j ∧
      t.getReg .x9 = frame (2*j + (word s (frame j) 24).toNat % 2) ∧
      t.getReg .x8 = frame (2*j + 1 - (word s (frame j) 24).toNat % 2) ∧
      t.getReg .x13 = word s (frame j) 24 ∧
      t.getReg .x14 = TopSeek.side (word s (frame j) 24) := by
  obtain ⟨a, t, visit, keep, same, run, next, kp, fx4, x9, x8, x13, x14, _⟩ :=
    join_dispatch_raw code pc ptr nr hj span space left
  have liveF : TopSeek.live a = false := by rw [TopSeek.live, same, cursor]; rfl
  have batchT : TopSeek.batch a = true := by
    rw [TopSeek.batch, keep.regs .x7 (by decide)]; exact bne_iff_ne.mpr mode
  simp only [TopSeek.joinCost, TopSeek.joinPC, liveF, batchT, Bool.false_eq_true, if_false,
    if_true] at run next
  exact ⟨t, visit.trans run, next, kp, fx4 (by simp [batchT]), x9, x8, x13, x14⟩

theorem draw_long (c : CodeAt im b TopSeek.code) (pc : s.pc = loc b 24) (mode : s.getReg .x7 ≠ 0)
    (p : Span (s.getReg .x8) 64) (d : Span (s.getReg .x9) 64) (big : TopSeek.long s = true) :
    ∃ t, Steps im s 11 11 t ∧ t.pc = loc b 51 ∧ Kept s t ∧ t.getReg .x4 = s.getReg .x4 ∧
      t.getReg .x13 = s.getReg .x13 := by
  have bt : TopSeek.batch s = true := bne_iff_ne.mpr mode
  obtain ⟨a, run1, apc, rng⟩ := TopSeek.range c pc p d
  simp only [TopSeek.rowCost, TopSeek.rowPC, bt, big, Bool.true_and, if_true] at run1 apc
  exact ⟨a, run1, apc, rng.toKept, rng.frame, rng.step⟩

theorem draw_scan_one (c : CodeAt im b TopSeek.code) (pc : s.pc = loc b 24)
    (mode : s.getReg .x7 ≠ 0)
    (p : Span (s.getReg .x8) 64) (d : Span (s.getReg .x9) 64) (small : TopSeek.long s = false)
    (valid : Span (TopSeek.current s) 32) (m : Nat)
    (lim : (TopSeek.clipped s).toNat = (s.getReg .x16).toNat + 32*m)
    (slots : ∀ i, i < m → Span (s.getReg .x16 + BitVec.ofNat 64 (32*i)) 32) :
    ∃ t k, Steps im s (TopSeek.rowCost s + 1 + k) (TopSeek.rowCost s + 1 + k) t ∧ Kept s t ∧
      TopSeek.rowCost s ≤ 14 ∧ t.getReg .x4 = s.getReg .x4 ∧
      t.getReg .x13 = s.getReg .x13 ∧ t.getReg .x14 = s.getReg .x14 ∧
      t.getReg .x20 = TopSeek.current s ∧
      ((t.pc = loc b 51 ∧ k = 4*m+1) ∨
        (t.pc = loc b 43 ∧ ∃ i, i < m ∧ k = 4*(i+1) ∧
          t.getReg .x16 = s.getReg .x16 + BitVec.ofNat 64 (32*(i+1)) ∧
          label s (s.getReg .x16 + BitVec.ofNat 64 (32*i)) = label s (TopSeek.current s) ∧
          ∀ i', i' < i →
            label s (s.getReg .x16 + BitVec.ofNat 64 (32*i')) ≠ label s (TopSeek.current s))) := by
  have bt : TopSeek.batch s = true := bne_iff_ne.mpr mode
  have rc : TopSeek.rowCost s ≤ 14 := by
    simp only [TopSeek.rowCost, bt, small, if_true, Bool.false_eq_true, if_false]; split_ifs <;> omega
  obtain ⟨t, k, run, kp, rest⟩ := draw_scan_of c pc p d
    (by simp only [TopSeek.rowPC, bt, small, Bool.true_and, Bool.false_eq_true, if_false])
    valid m lim slots
  exact ⟨t, k, run, kp, rc, rest⟩
end
section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open TopSeek (loc Span)
variable {im : Image} {b : Word} {q u : MachineState} {M : Nat → Nat} {c st : Nat → Nat}
  {cur : Nat → Word} {f x p : Nat}

theorem inList_done (heap : HeapUpTo f q u c st cur) (mem : JMem q u f c) {k i : Nat} {y : Word}
    (fk : f < k) (hk : k < 824) (eq : y.toNat = listStart q k + 32 * i) (room : i < c k) :
    InList u k y :=
  ⟨i, by rw [heap.start k (by omega) hk]; exact eq,
    by rw [heap.start k (by omega) hk]; have := (mem.ends k fk hk).1; omega⟩

theorem match_one (seekCode : CodeAt im b TopSeek.code)
    (tips : CodeAt im (TopSeek.loc b 65) TopHash.code)
    (twins : CodeAt im (TopSeek.loc b 65 + 308) TopTwins.code)
    (shape : Shape q M) (heap : HeapUpTo f q u c st cur) (mem : JMem q u f c)
    (top : ∀ j, 2 ≤ j → j < 824 → listStart q j + 72 * cap j ≤ 2^24)
    (ports : TopHash.Ports u) (x6 : u.getReg .x6 = frame 1) (mode : u.getReg .x7 = 1)
    (pc : u.pc = loc b 43) (at43 : MatchAt q u f x p)
    (lo : 2 ≤ f) (hf : f < 412) (room : c f < cap f)
    (hd : x / 2 < c (drawChild f x)) (hq1 : 1 ≤ p) (hq : p ≤ c (otherChild f x)) (hash : Hash) :
    ∃ v kk, FixedSegment im hash (Eq v) u 1 (5 + (60 + kk)) ∧ kk ≤ 7 * c f + 8 ∧
      v.pc = b ∧ v.getReg .x4 = frame f ∧
      (∀ i, i ∉ storeScratch → i ∉ TopSeek.scratch → v.getReg i = u.getReg i) ∧
      HeapUpTo f q v (Function.update c f (c f + 1)) st (Function.update cur f (u.getReg .x16)) ∧
      LazyKeep q u v f := by
  have d2 : f < drawChild f x := by unfold drawChild; omega
  have d3 : drawChild f x < 824 := by unfold drawChild; omega
  have o2 : f < otherChild f x := by unfold otherChild; omega
  have o3 : otherChild f x < 824 := by unfold otherChild; omega
  have dcap := mem.bound _ d2 d3
  have ocap := mem.bound _ o2 o3
  have olo := shape.listLo _ (by omega) o3
  have otop := shape.listTop _ (by omega) o3

  obtain ⟨t, run, tpc, w, x17, x18⟩ :=
    TopSeek.matched seekCode pc (by rw [at43.ptr]; exact frame_span (by omega))
  have x16small : (u.getReg .x16).toNat < 2^32 := by rw [at43.cursor]; omega
  have ht : HeapUpTo f q t c st (Function.update cur f (u.getReg .x16)) := by
    have := heap.after_cursor at43.ptr (by omega) hf w
    rwa [ptr_truncate x16small] at this
  have sa := stateAddr_frame (s := u) at43.ptr
  have keepT : LazyKeep q u t f := fun a _ h24 _ _ => w.keep a (by rw [sa]; exact h24)
  have tr (i : Reg) (hi : i ∉ TopSeek.scratch) : t.getReg i = u.getReg i := w.regs i hi
  have ptrT : t.getReg .x4 = frame f := by rw [w.frame, at43.ptr]

  have inT {k : Nat} {y : Word} (fk : f < k) (hk : k < 824) (h : InList u k y) : InList t k y := by
    have e : t.getMem (frame k) = u.getMem (frame k) := w.keep _ (by
      rw [sa]; exact agree_write (by omega) (.inr ⟨k, hk, rfl⟩))
    obtain ⟨i, a1, a2⟩ := h
    exact ⟨i, by unfold listStart at a1 ⊢; rw [e]; exact a1,
      by unfold listStart listEnd at a2 ⊢; rw [e]; exact a2⟩
  have prev : (u.getReg .x16 - 32).toNat = listStart q (otherChild f x) + 32 * (p - 1) := by
    rw [BitVec.toNat_sub, show (32 : Word).toNat = 32 from rfl, at43.cursor]
    omega
  have inDraw : InList t (drawChild f x) (u.getReg .x20) :=
    inT d2 d3 (inList_done heap mem d2 d3 at43.drawn hd)
  have inOther : InList t (otherChild f x) (u.getReg .x16 - 32) :=
    inT o2 o3 (inList_done heap mem o2 o3 prev (by omega))
  have sides : InList t (2*f) (t.getReg .x17) ∧ InList t (2*f+1) (t.getReg .x18) := by
    rw [x17, x18]
    rcases Nat.mod_two_eq_zero_or_one x with h | h
    · have z : (u.getReg .x14 != 0) = false := by
        have : u.getReg .x14 = 0 := by
          apply BitVec.eq_of_toNat_eq; rw [at43.side, h]; rfl
        rw [this]; rfl
      simp only [z, Bool.false_eq_true, if_false]
      have e1 : drawChild f x = 2*f := by unfold drawChild; omega
      have e2 : otherChild f x = 2*f+1 := by unfold otherChild; omega
      rw [e1] at inDraw; rw [e2] at inOther
      exact ⟨inDraw, inOther⟩
    · have z : (u.getReg .x14 != 0) = true := by
        have : u.getReg .x14 ≠ 0 := by
          intro e; have := congrArg BitVec.toNat e; rw [at43.side, h] at this; exact absurd this (by decide)
        simpa using this
      simp only [z, if_true]
      have e1 : drawChild f x = 2*f+1 := by unfold drawChild; omega
      have e2 : otherChild f x = 2*f := by unfold otherChild; omega
      rw [e1] at inDraw; rw [e2] at inOther
      exact ⟨inOther, inDraw⟩
  have span16 {k : Nat} {y : Word} (fk : f < k) (k3 : k < 824) (h : InList t k y) :
      TopHash.Span y 16 := by
    obtain ⟨i, eq, rm⟩ := h
    have := shape.listLo k (by omega) k3
    have := shape.listAlign k (by omega) k3
    have := shape.listTop k (by omega) k3
    have := ht.start k (by omega) k3
    have e : t.getMem (frame k) = u.getMem (frame k) := w.keep _ (by
      rw [sa]; exact agree_write (by omega) (.inr ⟨k, k3, rfl⟩))
    have le : listEnd t k ≤ listStart q k + 64 * cap k := by
      unfold listEnd; rw [e]; exact (mem.ends k fk k3).2
    have := top k (by omega) k3
    exact ⟨by omega, by unfold MEMORY_BYTES; omega, by omega⟩

  obtain ⟨space, fit, modEq, aligned, entries, slotRoom, fa, before, nodeSpan⟩ :=
    ht.store_inputs shape ptrT lo le_rfl (by omega) room
  have portsT : TopHash.Ports t := by
    obtain ⟨a1, a2, a3, a4, a5⟩ := ports
    exact ⟨(tr .x5 (by decide)).trans a1, (tr .x10 (by decide)).trans a2,
      (tr .x11 (by decide)).trans a3, (tr .x12 (by decide)).trans a4,
      (tr .x27 (by decide)).trans a5⟩
  have nonroot : t.getReg .x4 ≠ t.getReg .x6 := by
    rw [ptrT, tr .x6 (by decide), x6]; intro e; have := congrArg BitVec.toNat e
    rw [frame_nat (by omega), frame_nat (by decide)] at this; omega
  have ready : TopHash.PairReady t :=
    ⟨portsT, nonroot, nodeSpan, span16 (by omega) (by omega) sides.1,
      span16 (by omega) (by omega) sides.2⟩
  obtain ⟨u1, v, kk, path, hkk, exit, vpc, saved⟩ :=
    pair_insert tips twins (by rw [tpc, loc_pair]) ready space fit modEq aligned entries
      slotRoom fa before hash
  have store : Store t t u1 v (c f) (TopSeek.loc b 65 + 308) :=
    ⟨rfl, rfl, ⟨_, _, _, _, saved⟩, exit⟩
  have hv := ht.after_store shape ptrT lo le_rfl (by omega) room store
  have memKeep := store_mem' ht shape ptrT lo le_rfl (by omega) room store
  have regs (i : Reg) (hi : i ∉ storeScratch) : v.getReg i = t.getReg i :=
    Store.regs ⟨RegsPreserved.refl _ _, rfl⟩ saved exit i hi
  refine ⟨v, kk, FixedSegment.steps run path.fixed, hkk, ?_, ?_, ?_, hv,
    keepT.trans fun a h1 _ h3 h4 => memKeep a h1 h3 h4⟩
  · rw [vpc, tr .x7 (by decide), mode, target_one]
  · rw [exit.regs .x4 (by decide)]
    obtain ⟨p, parsed, _, entry⟩ := saved
    rw [entry.kept .x4 (by decide), parsed.regs .x4 (by decide), ptrT]
  · intro i h1 h2; rw [regs i h1, tr i h2]
end
section
open RiscvZkvm.Rv64
def jkept : List Reg := [.x2, .x3, .x5, .x6, .x10, .x11, .x12, .x27]

theorem jkept_kept : ∀ i ∈ jkept, i ∈ kept := by decide

structure JAt (b : Word) (r : MachineState) (M : Nat → Nat) (pcv : Word) (f : Nat)
    (c st : Nat → Nat) (cur : Nat → Word) (q s : MachineState) : Prop where
  pc : s.pc = pcv
  mode : s.getReg .x7 = 1
  ptr : s.getReg .x4 = frame f
  lo : 2 ≤ f
  hi : f < 412
  heap : HeapUpTo f q s c st cur
  shape : Shape q M
  apart : ∀ j k, 2 ≤ j → j < k → k < 824 → listStart q j + 72 * cap j ≤ listStart q k
  top : ∀ j, 2 ≤ j → j < 824 → listStart q j + 72 * cap j ≤ 2^24
  above : ∀ j, 2 ≤ j → j < 824 → 0xc0000 ≤ listStart q j
  mem : JMem q s f c
  regs : ∀ i ∈ jkept, s.getReg i = r.getReg i
  rootReg : r.getReg .x6 = frame 1
  ports : TopHash.Ports r
  start : ∀ j, 1 ≤ j → j < 824 → listStart q j = listStart r j
  free : ¬ Written q 0xb2000
  link : q.getMem 0xb2000 = r.getMem 0xb2000
  stepOk : ∀ j, 2 ≤ j → j ≤ f → st j ≤ stepCap j
  curOk : ∀ j, 2 ≤ j → j ≤ f → CurOk r c st cur j
  low : ∀ j, 2 ≤ j → j < f → LowOk st cur j

variable {b : Word} {r q s t : MachineState} {M : Nat → Nat} {pcv pcv' : Word} {f : Nat}
variable {c st c' st' : Nat → Nat} {cur cur' : Nat → Word}

theorem JAt.portsS (h : JAt b r M pcv f c st cur q s) : TopHash.Ports s := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := h.ports
  exact ⟨(h.regs .x5 (by simp [jkept])).trans a1, (h.regs .x10 (by simp [jkept])).trans a2,
    (h.regs .x11 (by simp [jkept])).trans a3, (h.regs .x12 (by simp [jkept])).trans a4,
    (h.regs .x27 (by simp [jkept])).trans a5⟩

theorem JAt.x6 (h : JAt b r M pcv f c st cur q s) : s.getReg .x6 = frame 1 :=
  (h.regs .x6 (by simp [jkept])).trans h.rootReg

theorem JAt.move (h : JAt b r M pcv f c st cur q s) (pc : t.pc = pcv')
    (heap : HeapUpTo f q t c' st' cur') (keep : LazyKeep q s t f)
    (regs : ∀ i, i ∈ jkept → t.getReg i = s.getReg i) (x7 : t.getReg .x7 = s.getReg .x7)
    (ptr : t.getReg .x4 = frame f) (same : ∀ j, f < j → c' j = c j)
    (stepOk : ∀ j, 2 ≤ j → j ≤ f → st' j ≤ stepCap j)
    (curOk : ∀ j, 2 ≤ j → j ≤ f → CurOk r c' st' cur' j)
    (stOff : ∀ j, j ≠ f → st' j = st j) (curOff : ∀ j, j ≠ f → cur' j = cur j) :
    JAt b r M pcv' f c' st' cur' q t :=
  ⟨pc, x7.trans h.mode, ptr, h.lo, h.hi, heap, h.shape, h.apart, h.top, h.above,
    h.mem.move keep h.shape h.apart h.top h.lo (by have := h.hi; omega) same,
    fun i hi => (regs i hi).trans (h.regs i hi), h.rootReg, h.ports, h.start, h.free, h.link,
    stepOk, curOk, fun j a b' => by
      have l := h.low j a b'; unfold LowOk at l ⊢
      rw [stOff j (by omega), curOff j (by omega)]; exact l⟩

theorem curOk_other {j : Nat} (h : CurOk r c st cur j) (hj : j < f)
    (sc : ∀ k, f ≤ k → c k ≤ c' k) (eq : ∀ k, k < f → c' k = c k)
    (ss : st' j = st j) (cc : cur' j = cur j) : CurOk r c' st' cur' j := by
  intro hy
  rw [cc] at hy
  obtain ⟨lt, i, i1, i2, i3, e⟩ := h hy
  refine ⟨by rw [ss]; exact lt, i, i1, by rw [ss]; exact i2, ?_, by rw [cc, ss]; exact e⟩
  rw [ss]
  by_cases o : otherChild j (st j) < f
  · rw [eq _ o]; exact i3
  · exact i3.trans (sc _ (by omega))
end
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open TopSeek (loc Span Kept word)
variable {im : Image} {b : Word} {r q s u : MachineState} {M : Nat → Nat} {pcv pcv' : Word} {f : Nat}
variable {c st : Nat → Nat} {cur : Nat → Word}

theorem HeapUpTo.congr (h : HeapUpTo f q s c st cur) (e : u.mem = s.mem) : HeapUpTo f q u c st cur := by
  have g (a : Word) : u.getMem a = s.getMem a := by simp only [MachineState.getMem, e]
  have w (a : Word) (d : Nat) : TopSeek.word u a d = TopSeek.word s a d := by
    simp only [TopSeek.word, g]
  refine ⟨fun j a b => ?_, fun j a b c' => ?_, h.bound, fun j a b c' => ?_, fun j a b c' => ?_,
    fun a n => (g a).trans (h.outside a n)⟩
  · unfold listStart; rw [g]; exact h.start j a b
  · unfold listEnd; rw [g]; exact h.finish j a b c'
  · rw [w]; exact h.step j a b c'
  · rw [w]; exact h.cursor j a b c'

theorem JAt.kept_move (h : JAt b r M pcv f c st cur q s) (keep : Kept s u) (pc : u.pc = pcv')
    (ptr : u.getReg .x4 = frame f) : JAt b r M pcv' f c st cur q u :=
  h.move pc (h.heap.congr keep.mem) (LazyKeep.of_mem keep.mem)
    (fun i hi => keep.regs i (kept_safe (jkept_kept i hi))) (keep.regs .x7 (by decide)) ptr (fun _ _ => rfl)
    h.stepOk h.curOk (fun _ _ => rfl) (fun _ _ => rfl)

structure FrameWords (q s : MachineState) (f : Nat) (c st : Nat → Nat) (cur : Nat → Word) : Prop where
  span : Span (frame f) 64
  nr : frame f ≠ s.getReg .x6
  left : word s (frame f) 16 = frame (2*f)
  endN : (word s (frame f) 4).toNat = listStart q f + 32 * c f
  limN : (word s (frame f) 8).toNat = listStart q f + 32 * cap f
  step : word s (frame f) 24 = BitVec.ofNat 64 (st f)
  stepN : (word s (frame f) 24).toNat = st f
  cursor : word s (frame f) 28 = cur f

theorem JAt.words (h : JAt b r M pcv f c st cur q s) : FrameWords q s f c st cur := by
  have lo := h.lo; have hf := h.hi
  have sc : stepCap f ≤ 2*7183+1 := by have := cap_small (2*f); unfold stepCap; omega
  have sok := h.stepOk f (by omega) le_rfl
  refine ⟨frame_span (by omega), by rw [h.x6]; exact frame_ne_one lo (by omega), ?_, ?_, ?_,
    h.heap.step f (by omega) le_rfl hf, ?_, h.heap.cursor f (by omega) le_rfl hf⟩
  · rw [word_lo s _ 16 rfl rfl, lo32,
      h.heap.static h.shape (by omega) (by omega) 16 (by decide) (by decide) (by decide) (by decide)]
    have l := h.shape.left f (by omega) (by omega)
    rw [lo32, if_pos hf] at l; exact l
  · rw [word_hi s _ 4 0 rfl rfl, hi32, BitVec.add_zero, toNat_zext32,
      ← h.heap.finish f lo le_rfl (by omega)]; rfl
  · rw [word_lo s _ 8 rfl rfl, lo32,
      h.heap.static h.shape (by omega) (by omega) 8 (by decide) (by decide) (by decide) (by decide)]
    exact h.shape.limit f lo (by omega)
  · rw [h.heap.step f (by omega) le_rfl hf, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem JAt.full (code : CodeAt im b TopSeek.code) (h : JAt b r M b f c st cur q s)
    (isFull : c f = cap f) :
    ∃ t, Steps im s 4 4 t ∧ JAt b r M (loc b 159) f c st cur q t := by
  have fw := h.words
  have rootF : TopSeek.root s = false := by
    rw [TopSeek.root, h.ptr]; simpa using fw.nr
  have fullT : TopSeek.full s = true := by
    unfold TopSeek.full TopSeek.field; rw [h.ptr]
    simp only [BitVec.ult, Bool.not_eq_true', decide_eq_false_iff_not]
    rw [fw.endN, fw.limN, isFull]; omega
  obtain ⟨t, run, tpc, x4, keep⟩ := TopSeek.seek code h.pc (by rw [h.ptr]; exact fw.span)
  simp only [TopSeek.seekPC, TopSeek.seekCost, rootF, fullT, Bool.false_eq_true, if_false,
    if_true] at run tpc
  exact ⟨t, run, h.kept_move keep tpc (x4.trans h.ptr)⟩

theorem drawRegs_of {t : MachineState} (fw : FrameWords q s f c st cur) (hf : f < 412)
    (x9 : t.getReg .x9 = frame (2*f + (word s (frame f) 24).toNat % 2))
    (x8 : t.getReg .x8 = frame (2*f + 1 - (word s (frame f) 24).toNat % 2))
    (x13 : t.getReg .x13 = word s (frame f) 24)
    (x14 : t.getReg .x14 = TopSeek.side (word s (frame f) 24)) : DrawRegs t f (st f) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [x9, fw.stepN]; rfl
  · rw [x8, fw.stepN]; rfl
  · rw [x13, fw.step]
  · rw [x14, TopSeek.side, BitVec.toNat_and, fw.stepN, show (1 : Word).toNat = 1 from rfl,
      Nat.and_one_is_mod]

theorem JAt.fresh (code : CodeAt im b TopSeek.code) (h : JAt b r M b f c st cur q s)
    (room : c f < cap f) (fresh : cur f = 0) :
    (c (2*f) + c (2*f+1) ≤ st f ∧ ∃ t, Steps im s 25 25 t ∧ JAt b r M (loc b 159) f c st cur q t) ∨
    (st f < c (2*f) + c (2*f+1) ∧ ∃ u, Steps im s 26 26 u ∧ u.pc = loc b 24 ∧ Kept s u ∧
      AtRange q u f (st f) 0) := by
  have fw := h.words
  have lo := h.lo; have hf := h.hi
  have space : (word s (frame f) 4).ult (word s (frame f) 8) = true := by
    simp only [BitVec.ult, decide_eq_true_eq]; rw [fw.endN, fw.limN]; omega
  obtain ⟨a, run, apc, keepA, x4, x9, x8, x13, x14⟩ :=
    fresh_dispatch code h.pc h.ptr fw.nr (by omega) fw.span space fw.left
      (by rw [fw.cursor, fresh]) (by rw [h.mode]; decide)
  have regs := drawRegs_of fw hf x9 x8 x13 x14
  have d3 : drawChild f (st f) < 824 := by unfold drawChild; omega
  have o3 : otherChild f (st f) < 824 := by unfold otherChild; omega
  have sc : stepCap f ≤ 2*7183+1 := by have := cap_small (2*f); unfold stepCap; omega
  have sok := h.stepOk f (by omega) le_rfl
  have di := done_iff h.heap h.mem h.shape h.top keepA.mem (by omega) hf regs (by omega)
  obtain ⟨t, run2, tpc, row, x16, _⟩ :=
    TopSeek.batch_draw code apc (by rw [regs.partner]; exact frame_span o3)
      (by rw [regs.drawn]; exact frame_span d3)
  by_cases dn : TopSeek.done a = true
  · rw [if_pos dn] at run2 tpc
    refine .inl ⟨di.mp dn, t, run.trans run2, h.kept_move (keepA.trans row.toKept) tpc ?_⟩
    rw [row.frame, x4]
  · rw [if_neg dn] at run2 tpc
    refine .inr ⟨by have := mt di.mpr dn; omega, t, run.trans run2, tpc, keepA.trans row.toKept,
      ⟨by rw [row.frame, x4], by rw [row.draw]; exact regs.drawn,
        by rw [row.other]; exact regs.partner, by rw [row.step]; exact regs.step,
        by rw [row.side]; exact regs.side, ?_⟩⟩
    have o2 : f < otherChild f (st f) := by unfold otherChild; omega
    rw [x16, start_nat h.heap h.mem h.shape h.top keepA.mem regs.partner o2 o3]; ring

theorem JAt.live (code : CodeAt im b TopSeek.code) (h : JAt b r M b f c st cur q s)
    (room : c f < cap f) (live : cur f ≠ 0) :
    ∃ u i, Steps im s 15 15 u ∧ u.pc = loc b 24 ∧ Kept s u ∧ AtRange q u f (st f) i ∧
      1 ≤ i ∧ i ≤ owed (st f) ∧ i ≤ c (otherChild f (st f)) ∧ st f < stepCap f ∧
      pos r f (st f) (cur f) = i := by
  have fw := h.words
  have lo := h.lo; have hf := h.hi
  have space : (word s (frame f) 4).ult (word s (frame f) 8) = true := by
    simp only [BitVec.ult, decide_eq_true_eq]; rw [fw.endN, fw.limN]; omega
  obtain ⟨lt, i, i1, i2, i3, curN⟩ := h.curOk f (by omega) le_rfl live
  obtain ⟨t, run, tpc, keep, x4, x9, x8, x13, x14, x16⟩ :=
    live_dispatch code h.pc h.ptr fw.nr (by omega) fw.span space fw.left fw.cursor live
  have regs := drawRegs_of fw hf x9 x8 x13 x14
  refine ⟨t, i, run, tpc, keep, ⟨x4, regs.drawn, regs.partner, regs.step, regs.side, ?_⟩,
    i1, i2, i3, lt, pos_of curN⟩
  rw [x16, curN, h.start _ (by unfold otherChild; omega) (by unfold otherChild; omega)]

theorem JAt.advance (code : CodeAt im b TopSeek.code) (h : JAt b r M b f c st cur q s)
    (pc : u.pc = loc b 51) (keep : Kept s u) (x4 : u.getReg .x4 = frame f)
    (x13 : u.getReg .x13 = BitVec.ofNat 64 (st f)) (lt : st f < stepCap f) :
    ∃ t, Steps im u 4 4 t ∧
      JAt b r M b f c (Function.update st f (st f + 1)) (Function.update cur f 0) q t := by
  have lo := h.lo; have hf := h.hi
  have sc : stepCap f ≤ 2*7183+1 := by have := cap_small (2*f); unfold stepCap; omega
  have hu := h.heap.congr keep.mem
  obtain ⟨t, run, tpc, w, _⟩ := TopSeek.advance code pc (by rw [x4]; exact frame_span (by omega))
  have ht := hu.after_advance x4 (by omega) hf x13 (by omega) w
  have sa := stateAddr_frame (s := u) x4
  have keepT : LazyKeep q s t f := fun a _ h24 _ _ => by
    rw [w.keep a (by rw [sa]; exact h24)]; simp only [MachineState.getMem, keep.mem]
  refine ⟨t, run, h.move tpc ht keepT (fun i hi => ?_) ?_ (by rw [w.frame, x4]) (fun _ _ => rfl)
    (fun j a b' => ?_) (fun j a b' => ?_) (fun j e => Function.update_of_ne e _ _)
    (fun j e => Function.update_of_ne e _ _)⟩
  · rw [w.regs i (kept_safe (jkept_kept i hi)), keep.regs i (kept_safe (jkept_kept i hi))]
  · rw [w.regs .x7 (by decide), keep.regs .x7 (by decide)]
  · by_cases e : j = f
    · subst e; rw [Function.update_self]; omega
    · rw [Function.update_of_ne e]; exact h.stepOk j a b'
  · by_cases e : j = f
    · subst e; intro hy; rw [Function.update_self] at hy; exact absurd rfl hy
    · exact curOk_other (f := f) (h.curOk j a b') (by omega) (fun _ _ => le_rfl) (fun _ _ => rfl)
        (Function.update_of_ne e _ _) (Function.update_of_ne e _ _)
end
end
end Alias29.U2752.SignerLog.HT3Walk
