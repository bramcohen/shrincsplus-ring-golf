import SignLogHeapSeek2752
import SignLogHeadCalls2752

namespace Alias29.U2752.TopSeek.Deep
set_option maxRecDepth 20000
set_option maxHeartbeats 2400000

section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LogHeap.Seek (Window)
variable {im : Image} {base : Word} {s t u : MachineState}

private theorem tested (base : Word) (s : MachineState) :
    (out base 39 exhausted.res s).pc = loc base (if past s then 51 else 40) :=
  branch 0x1030 0x1004 rfl (by decide) (by decide)

theorem exhaust (c : Window im base) (pc : s.pc = loc base 39)
    (stop : past s = true) :
    ∃ t, Steps im s 1 1 t ∧ t.pc = loc base 51 ∧ Cursor s t := by
  have run := c.segment exhausted rfl (by decide) (by intro l; cases l <;> rfl) pc trivial
  have next := tested base s
  rw [if_pos stop] at next
  exact ⟨_, run, next, kept rfl rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem compare (c : Window im base) (pc : s.pc = loc base 39)
    (more : (s.getReg .x16).ult (s.getReg .x22) = true) (valid : Span (s.getReg .x16) 32) :
    ∃ t, Steps im s 4 4 t ∧
      t.pc = loc base (if s.getReg .x21 != label s (s.getReg .x16) then 39 else 43) ∧
      Cursor s t ∧ t.getReg .x16 = s.getReg .x16 + 32 := by
  have run := c.segment exhausted rfl (by decide) (by intro l; cases l <;> rfl) pc trivial
  have next := tested base s
  rw [if_neg (by rw [past, more]; decide)] at next
  have read := c.segment compareLabel rfl (by decide) (by intro l; cases l <;> rfl) next (by
    simp only [Result.obligs, compareLabel.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
    exact ⟨valid.1, valid.load 24 (by decide) (by decide)⟩)
  have keep : Kept s (out base 39 exhausted.res s) := kept rfl rfl
  exact ⟨_, run.trans read, branch 0xffc 0x100c rfl (by decide) (by decide),
    ⟨keep.trans (kept rfl rfl), rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩

theorem advance (c : Window im base) (pc : s.pc = loc base 51)
    (valid : Span (s.getReg .x4) 64) :
    ∃ t, Steps im s 4 4 t ∧ t.pc = base ∧ Write s t (incWord s) ∧
      t.getReg .x13 = s.getReg .x13 + 1 := by
  have run := c.segment increment rfl (by decide) (by intro l; cases l <;> rfl) pc (by
    simp only [Result.obligs, increment.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
    exact ⟨valid.load 28 (by decide) (by decide), valid.1, valid.load 24 (by decide) (by decide)⟩)
  have back : (out base 51 increment.res s).pc = loc base 0 := dest (x := 0xf34) rfl (by decide)
  rw [loc, Nat.mul_zero, BitVec.add_zero] at back
  have mem (a : Word) : (out base 51 increment.res s).getMem a =
      if a = stateAddr s then incWord s else s.getMem a := rfl
  refine ⟨_, run, back, ⟨SymState.regsPreserved (st := increment.res.st) (by decide) s _,
    rfl, ?_, ?_⟩, rfl⟩
  · rw [mem, if_pos rfl]
  · intro a ne; rw [mem, if_neg ne]

private theorem before {w : Word} (a : Cursor s t) (b : Write t u w) :
    Write s u w := by
  have addr : stateAddr t = stateAddr s := congrArg (· + 24) a.frame
  refine ⟨a.regs.trans b.regs (fun _ h => h) (fun _ h => h), b.frame.trans a.frame,
    addr ▸ b.stored, ?_⟩
  intro p h
  rw [b.keep _ (by rw [addr]; exact h), MachineState.getMem, a.mem]
  rfl

theorem skip (c : Window im base) (pc : s.pc = loc base 39) {n : Nat} (no : Skipped s n) :
    ∃ t, Steps im s (4*n) (4*n) t ∧ t.pc = loc base 39 ∧ Cursor s t ∧
      t.getReg .x16 = slot s n := by
  induction n with
  | zero =>
    refine ⟨s, .refl _, pc, ⟨⟨.refl _ _, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
    rw [slot, Nat.mul_zero, BitVec.add_zero]
  | succ n ih =>
    obtain ⟨u, st, here, a, pos⟩ := ih (fun i hi => no i (by omega))
    obtain ⟨⟨more, valid⟩, diff⟩ := no n (by omega)
    obtain ⟨t, run, next, b, inc⟩ := compare c here (by rw [pos, a.limit]; exact more)
      (by rw [pos]; exact valid)
    have miss : u.getReg .x21 ≠ label u (u.getReg .x16) := by
      rw [pos, a.key, label, word, MachineState.getMem, a.mem]
      exact diff
    rw [if_pos (bne_iff_ne.mpr miss)] at next
    rw [Nat.mul_succ]
    refine ⟨t, st.trans run, next, a.trans b, ?_⟩
    rw [inc, pos, slot, slot, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]
    rfl



theorem found (c : Window im base)
    {j : Nat} (choosePair : Matched im base j) (pc : s.pc = loc base 39)
    (valid : Span (s.getReg .x4) 64) {n : Nat} (no : Skipped s n)
    (present : Present s n) (eq : s.getReg .x21 = label s (slot s n)) :
    ∃ t, Steps im s (4*n+9) (4*n+9) t ∧ t.pc = loc base j ∧
      Write s t (replaceWord32 (s.getMem (stateAddr s)) 1 ((slot s n + 32).truncate 32)) ∧
      t.getReg .x17 = (if s.getReg .x14 != 0 then slot s n else s.getReg .x20) ∧
      t.getReg .x18 = (if s.getReg .x14 != 0 then s.getReg .x20 else slot s n) := by
  obtain ⟨u, run, here, a, pos⟩ := skip c pc no
  obtain ⟨v, test, next, b, inc⟩ := compare c here (by rw [pos, a.limit]; exact present.1)
    (by rw [pos]; exact present.2)
  have hit : u.getReg .x21 = label u (u.getReg .x16) := by
    rw [pos, a.key, label, word, MachineState.getMem, a.mem]
    exact eq
  rw [if_neg (by rw [hit]; simp)] at next
  have both := a.trans b
  obtain ⟨t, choose, destPC, write, left, right⟩ := choosePair next (by rw [both.frame]; exact valid)
  rw [pos] at inc
  rw [both.side, both.draw, inc, BitVec.add_sub_cancel] at left right
  have stored := before both write
  rw [savedWord, stateAddr, both.frame, inc, MachineState.getMem, both.mem] at stored
  exact ⟨t, (run.trans test).trans choose, destPC, stored, left, right⟩



theorem exhausted_range (c : Window im base) (pc : s.pc = loc base 39)
    (valid : Span (s.getReg .x4) 64) {n : Nat} (no : Skipped s n)
    (endOfRow : (slot s n).ult (s.getReg .x22) = false) :
    ∃ t, Steps im s (4*n+5) (4*n+5) t ∧ t.pc = base ∧ Write s t (incWord s) ∧
      t.getReg .x13 = s.getReg .x13 + 1 := by
  obtain ⟨u, run, here, a, pos⟩ := skip c pc no
  obtain ⟨v, test, next, b⟩ := exhaust c here (by rw [past, pos, a.limit, endOfRow]; rfl)
  have both := a.trans b
  obtain ⟨t, step, destPC, write, inc⟩ := advance c next (by rw [both.frame]; exact valid)
  have stored := before both write
  rw [incWord, stateAddr, both.frame, both.step, MachineState.getMem, both.mem] at stored
  rw [both.step] at inc
  exact ⟨t, (run.trans test).trans step, destPC, stored, inc⟩

theorem partners (c : Window im base)
    {j : Nat} (choosePair : Matched im base j) (pc : s.pc = loc base 39)
    (frame : Span (s.getReg .x4) 64) (n : Nat) (space : Span (s.getReg .x16) (32*n))
    (endOfRow : (s.getReg .x22).toNat = (s.getReg .x16).toNat + 32*n) :
    ∃ t k, Steps im s k k t ∧ k ≤ 4*n+5 ∧
      ((k = 4*n+5 ∧ Skipped s n ∧ t.pc = base ∧ Write s t (incWord s)) ∨
       ∃ i < n, k = 4*(i+1)+5 ∧ Skipped s i ∧ s.getReg .x21 = label s (slot s i) ∧ t.pc = loc base j ∧
         Write s t (replaceWord32 (s.getMem (stateAddr s)) 1 ((slot s i + 32).truncate 32)) ∧
         t.getReg .x17 = (if s.getReg .x14 != 0 then slot s i else s.getReg .x20) ∧
         t.getReg .x18 = (if s.getReg .x14 != 0 then s.getReg .x20 else slot s i)) := by
  obtain ⟨align, bound⟩ := space
  unfold MEMORY_BYTES at bound
  have addr (i : Nat) (hi : i ≤ n) : (slot s i).toNat = (s.getReg .x16).toNat + 32*i := by
    rw [slot, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 32*i < 2^64),
      Nat.mod_eq_of_lt (by omega)]
  have present (i : Nat) (hi : i < n) : Present s i := by
    simp only [Present, BitVec.ult, decide_eq_true_eq, Span, MEMORY_BYTES, addr i hi.le]
    omega
  by_cases someHit : ∃ i < n, s.getReg .x21 = label s (slot s i)
  · let i := Nat.find someHit
    obtain ⟨hi, hit⟩ := Nat.find_spec someHit
    have prev : Skipped s i := fun j hj =>
      ⟨present j (lt_trans hj hi), fun eq => Nat.find_min someHit hj ⟨lt_trans hj hi,eq⟩⟩
    obtain ⟨t, run, here, write, left, right⟩ := found c choosePair pc frame prev (present i hi) hit
    exact ⟨t, _, run, by unfold i; omega, .inr ⟨i,hi,by omega,prev,hit,here,write,left,right⟩⟩
  · have prev : Skipped s n := fun j hj => ⟨present j hj, fun eq => someHit ⟨j,hj,eq⟩⟩
    have stop : (slot s n).ult (s.getReg .x22) = false := by
      simp [BitVec.ult, addr n le_rfl, endOfRow]
    obtain ⟨t, run, here, write, _⟩ := exhausted_range c pc frame prev stop
    exact ⟨t, _, run, le_rfl, .inl ⟨rfl,prev,here,write⟩⟩
end

section
open ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (seekPC)
open LogHeap.Seek (Window installed)
open LogHeads (scanPC scanning scan_call)
variable {s : MachineState} {l : Layer}

theorem window (l : Layer) : Window SignerLog.image (LowerFrames.seekPC l) := ⟨l,installed l⟩

def matchAt (l : Layer) := LowerSeek.matchedIndex (LowerFrames.seekPC l)

theorem choose (l : Layer) : Matched SignerLog.image (LowerFrames.seekPC l) (matchAt l) := by
  intro s pc valid
  let a := out (LowerFrames.seekPC l) 43 putCursor.res s
  have saved : Steps SignerLog.image s 2 2 a :=
    (window l).segment putCursor rfl (by decide) (by intro z; cases z <;> rfl) pc (by
      simp only [Result.obligs,putCursor.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
      exact ⟨valid.1,valid.load 28 (by decide) (by decide)⟩)
  have ap : a.pc = loc (LowerFrames.seekPC l) (if s.getReg .x14 != 0 then 48 else 45) :=
    branch 0x1014 0x1008 rfl (by decide) (by decide)
  have update : Write s a (savedWord s) := by
    have mem (p : Word) : a.getMem p =
        if p = stateAddr s then savedWord s else s.getMem p := rfl
    exact ⟨SymState.regsPreserved (st := putCursor.res.st) (by decide) s _,rfl,
      (mem _).trans (if_pos rfl),fun p h => (mem p).trans (if_neg h)⟩
  have carry (t : MachineState) (k : Kept a t) (frame : t.getReg .x4 = s.getReg .x4) :
      Write s t (savedWord s) :=
    ⟨update.regs.trans k.regs (fun _ h => h) (fun _ h => h),frame,
      (congrFun k.mem _).trans update.stored,fun p h => (congrFun k.mem p).trans (update.keep p h)⟩
  have minus : s.getReg .x16 + 18446744073709551584#64 = s.getReg .x16 - 32 := by
    rw [BitVec.sub_eq_add_neg]; rfl
  by_cases side : (s.getReg .x14 != 0) = true
  · rw [if_pos side] at ap
    rw [if_pos side,if_pos side]
    cases l with
    | ht0 =>
      have code : CodeAt SignerLog.image (loc (LowerFrames.seekPC .ht0) 48) (part 48 3) :=
        CodeAt.of_take (by decide) (by decide) (by decide) rfl
      have choice := symRun_reloc rightDraw rfl code a ap trivial
      exact ⟨_,saved.trans choice,dest (x := 0x10cc) rfl (by decide),
        carry _ (kept rfl rfl) rfl,minus,rfl⟩
    | ht1 =>
      have code : CodeAt SignerLog.image (loc (LowerFrames.seekPC .ht1) 48) (LowerSeek.slice 48 3) :=
        CodeAt.of_take (by decide) (by decide) (by decide) rfl
      have choice := symRun_reloc LowerSeek.right rfl code a ap trivial
      exact ⟨_,saved.trans choice,dest (x := 0x110c) rfl (by decide),
        carry _ (kept rfl rfl) rfl,minus,rfl⟩
    | ht2 =>
      have code : CodeAt SignerLog.image (loc (LowerFrames.seekPC .ht2) 48) (LowerSeek.slice 48 3) :=
        CodeAt.of_take (by decide) (by decide) (by decide) rfl
      have choice := symRun_reloc LowerSeek.right rfl code a ap trivial
      exact ⟨_,saved.trans choice,dest (x := 0x110c) rfl (by decide),
        carry _ (kept rfl rfl) rfl,minus,rfl⟩
  · rw [if_neg side] at ap
    rw [if_neg side,if_neg side]
    cases l with
    | ht0 =>
      have code : CodeAt SignerLog.image (loc (LowerFrames.seekPC .ht0) 45) (part 45 3) :=
        CodeAt.of_take (by decide) (by decide) (by decide) rfl
      have choice := symRun_reloc leftDraw rfl code a ap trivial
      exact ⟨_,saved.trans choice,dest (x := 0x10d8) rfl (by decide),
        carry _ (kept rfl rfl) rfl,rfl,minus⟩
    | ht1 =>
      have code : CodeAt SignerLog.image (loc (LowerFrames.seekPC .ht1) 45) (LowerSeek.slice 45 3) :=
        CodeAt.of_take (by decide) (by decide) (by decide) rfl
      have choice := symRun_reloc LowerSeek.left rfl code a ap trivial
      exact ⟨_,saved.trans choice,dest (x := 0x1118) rfl (by decide),
        carry _ (kept rfl rfl) rfl,rfl,minus⟩
    | ht2 =>
      have code : CodeAt SignerLog.image (loc (LowerFrames.seekPC .ht2) 45) (LowerSeek.slice 45 3) :=
        CodeAt.of_take (by decide) (by decide) (by decide) rfl
      have choice := symRun_reloc LowerSeek.left rfl code a ap trivial
      exact ⟨_,saved.trans choice,dest (x := 0x1118) rfl (by decide),
        carry _ (kept rfl rfl) rfl,rfl,minus⟩

theorem load_tag (pc : s.pc = loc (LowerFrames.seekPC l) 38)
    (valid : Span (s.getReg .x20) 32) (deep : s.getReg .x4 ≠ s.getReg .x6) :
    ∃ t, Steps SignerLog.image s 4 4 t ∧ t.pc = loc (LowerFrames.seekPC l) 39 ∧
      t.mem = s.mem ∧ RegsPreserved [.x1,.x21] s t ∧
      t.getReg .x21 = label s (s.getReg .x20) := by
  have start : s.pc = scanPC l := pc.trans (by cases l <;> rfl)
  have last := LogHeads.Scan.deeper LogHeads.Scan.scanSite (s := scanning l s)
    rfl (valid.load 24 (by decide) (by decide)) deep
  refine ⟨_,(scan_call start).trans last,?_,rfl,?_,?_⟩
  · change ((scanPC l + 4) &&& ~~~1#64) = loc (LowerFrames.seekPC l) 39
    cases l <;> decide
  · intro z hz
    cases z <;> first | exact absurd hz (by decide) | rfl
  · rw [label,word_eq_getWord32 valid.1]
    rfl
end

end Alias29.U2752.TopSeek.Deep
