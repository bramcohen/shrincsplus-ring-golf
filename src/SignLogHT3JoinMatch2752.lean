import SignLogHT3JoinMem2752
import SignLogHT3WalkMatchInsert2752
import SignLogHT3BatchTipEvent2752

/-!
A mode-one match at a join (docs/reduction/SignLogHT3WalkReturnPlan2752.md, "Join phase design",
event 3). The first-pass `match_insert` with `HeapUpTo f` for `Heap`; the children are finished,
so the two sources lie in their complete prefixes (`JMem`). In mode one the twin scan returns to
the seek.

* `match_one` : one HASH block and `5 + 60 + kk` cycles with `kk ≤ 7·c f + 8`; the heap gains one
  record at `f` and the saved cursor; memory changes only where a lazy event may (`LazyKeep`).
-/
set_option autoImplicit false

namespace Alias29.U2752.SignerLog.HT3Walk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopSeek (loc label Span Kept)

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
  -- matched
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
  -- the children's lists are unchanged by the cursor write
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
  -- the pair insertion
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

#print axioms match_one

end Alias29.U2752.SignerLog.HT3Walk
