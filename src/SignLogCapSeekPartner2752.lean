import SignOwnerSeek

/-! The owner partner loop (offsets 39 to 64 of an owner seek window) on any image that
holds just that tail of the owner code. In the capped signer the key load at offset 38
is a call to the scan helper at 0x3c18, so the TopSeek and OwnerSeek lemmas, which assume
the whole owner window, do not apply as stated. The proofs are theirs, with each code
segment taken from the tail. -/
namespace Alias29.U2752.LogHeads.Bucket.Site.S11
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopSeek
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1600000

def scanTail : List (BitVec 32) := (ownerCode.drop 39).take 26

/-- The owner code from offset 39 on, at its place in an owner window. -/
def ScanWindow (im : Image) (base : Word) : Prop := CodeAt im (loc base 39) scanTail

variable {im : Image} {base : Word} {s t u : MachineState} {i n : Nat} {r : Result}

private theorem loc_add' (base : Word) (k : Nat) :
    loc base 39 + BitVec.ofNat 64 (4*k) = loc base (39 + k) := by
  unfold loc
  rw [BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

private theorem tail_slice (lo : 39 ≤ i) (bound : i+n ≤ 65) :
    (scanTail.drop (i-39)).take n = (ownerCode.drop i).take n := by
  obtain ⟨k,rfl⟩ : ∃ k, i = 39 + k := ⟨i-39,by omega⟩
  unfold scanTail
  rw [List.drop_take,List.drop_drop,List.take_take,show 39 + k - 39 = k by omega,
    Nat.min_eq_left (by omega)]

theorem ScanWindow.seg (c : ScanWindow im base)
    (run : symRun {} ((ownerCode.drop i).take n) 0x1000 n = some r)
    (indep : allPcIndep ((ownerCode.drop i).take n) = true) (bound : i+n ≤ 65)
    (pc : s.pc = loc base i) (valid : r.obligs s) (lo : 39 ≤ i := by decide) :
    Steps im s r.steps r.cycles (out base i r s) := by
  have len : scanTail.length = 26 := rfl
  have sub := CodeAt.sub c (i-39) n (by rw [len]; omega)
  rw [tail_slice lo bound,loc_add',show 39 + (i-39) = i by omega] at sub
  exact symRun_reloc run indep sub s pc valid

theorem ScanWindow.segment (c : ScanWindow im base)
    (run : symRun {} (part i n) 0x1000 n = some r)
    (indep : allPcIndep (part i n) = true) (bound : i+n ≤ 65)
    (same : (ownerCode.drop i).take n = part i n)
    (pc : s.pc = loc base i) (valid : r.obligs s) (lo : 39 ≤ i := by decide) :
    Steps im s r.steps r.cycles (out base i r s) := by
  rw [← same] at run indep
  exact c.seg run indep bound pc valid lo

private theorem tested (base : Word) (s : MachineState) :
    (out base 39 exhausted.res s).pc = loc base (if past s then 51 else 40) :=
  branch 0x1030 0x1004 rfl (by decide) (by decide)

theorem ScanWindow.exhaust (c : ScanWindow im base) (pc : s.pc = loc base 39)
    (stop : past s = true) :
    ∃ t, Steps im s 1 1 t ∧ t.pc = loc base 51 ∧ Cursor s t := by
  have run := c.segment exhausted rfl (by decide) rfl pc trivial
  have next := tested base s
  rw [if_pos stop] at next
  exact ⟨_, run, next, kept rfl rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem ScanWindow.compare (c : ScanWindow im base) (pc : s.pc = loc base 39)
    (more : (s.getReg .x16).ult (s.getReg .x22) = true) (valid : Span (s.getReg .x16) 32) :
    ∃ t, Steps im s 4 4 t ∧
      t.pc = loc base (if s.getReg .x21 != label s (s.getReg .x16) then 39 else 43) ∧
      Cursor s t ∧ t.getReg .x16 = s.getReg .x16 + 32 := by
  have run := c.segment exhausted rfl (by decide) rfl pc trivial
  have next := tested base s
  rw [if_neg (by rw [past, more]; decide)] at next
  have read := c.segment compareLabel rfl (by decide) rfl next (by
    simp only [Result.obligs, compareLabel.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
    exact ⟨valid.1, valid.load 24 (by decide) (by decide)⟩)
  have keep : Kept s (out base 39 exhausted.res s) := kept rfl rfl
  exact ⟨_, run.trans read, branch 0xffc 0x100c rfl (by decide) (by decide),
    ⟨keep.trans (kept rfl rfl), rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩

theorem ScanWindow.skip (c : ScanWindow im base) (pc : s.pc = loc base 39) {n : Nat}
    (no : Skipped s n) :
    ∃ t, Steps im s (4*n) (4*n) t ∧ t.pc = loc base 39 ∧ Cursor s t ∧
      t.getReg .x16 = slot s n := by
  induction n with
  | zero =>
    refine ⟨s, .refl _, pc, ⟨⟨.refl _ _, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
    rw [slot, Nat.mul_zero, BitVec.add_zero]
  | succ n ih =>
    obtain ⟨u, st, here, a, pos⟩ := ih (fun i hi => no i (by omega))
    obtain ⟨⟨more, valid⟩, diff⟩ := no n (by omega)
    obtain ⟨t, run, next, b, inc⟩ := c.compare here (by rw [pos, a.limit]; exact more)
      (by rw [pos]; exact valid)
    have miss : u.getReg .x21 ≠ label u (u.getReg .x16) := by
      rw [pos, a.key, label, word, MachineState.getMem, a.mem]
      exact diff
    rw [if_pos (bne_iff_ne.mpr miss)] at next
    rw [Nat.mul_succ]
    refine ⟨t, st.trans run, next, a.trans b, ?_⟩
    rw [inc, pos, slot, slot, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]
    rfl

theorem ScanWindow.advance (c : ScanWindow im base) (pc : s.pc = loc base 51)
    (valid : Span (s.getReg .x4) 64) :
    ∃ t, Steps im s 4 4 t ∧ t.pc = base ∧ Write s t (incWord s) ∧
      t.getReg .x13 = s.getReg .x13 + 1 := by
  have run := c.segment increment rfl (by decide) rfl pc (by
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

/-- The owner's matched block: save the cursor and order the pair, then go to 90. -/
theorem ScanWindow.matched (c : ScanWindow im base) : Matched im base 90 := by
  intro s pc valid
  let a := out base 43 putCursor.res s
  have run : Steps im s 2 2 a := c.segment putCursor rfl (by decide) rfl
    pc (by
    simp only [Result.obligs,putCursor.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
    exact ⟨valid.1,valid.load 28 (by decide) (by decide)⟩)
  have ap : a.pc = loc base (if s.getReg .x14 != 0 then 48 else 45) :=
    branch 0x1014 0x1008 rfl (by decide) (by decide)
  have mem (p : Word) : a.getMem p =
      if p = stateAddr s then savedWord s else s.getMem p := rfl
  have front : RegsPreserved scratch s a :=
    SymState.regsPreserved (st := putCursor.res.st) (by decide) s _
  have store (t : MachineState) (k : Kept a t) (frame : t.getReg .x4 = s.getReg .x4) :
      Write s t (savedWord s) := by
    have m (p : Word) : t.getMem p = a.getMem p := congrFun k.mem p
    exact ⟨front.trans k.regs (fun _ h => h) (fun _ h => h),frame,
      (m _).trans ((mem _).trans (if_pos rfl)),fun p h => (m p).trans ((mem p).trans (if_neg h))⟩
  have minus : s.getReg .x16 + 18446744073709551584#64 = s.getReg .x16 - 32 := by
    rw [BitVec.sub_eq_add_neg]; rfl
  by_cases side : (s.getReg .x14 != 0) = true
  · rw [if_pos side] at ap
    rw [if_pos side,if_pos side]
    have choice := c.seg OwnerSeek.right rfl (by decide) ap trivial
    exact ⟨_,run.trans choice,dest (x := 0x10a8) rfl (by decide),
      store _ (kept rfl rfl) rfl,minus,rfl⟩
  · rw [if_neg side] at ap
    rw [if_neg side,if_neg side]
    have choice := c.seg OwnerSeek.left rfl (by decide) ap trivial
    exact ⟨_,run.trans choice,dest (x := 0x10b4) rfl (by decide),
      store _ (kept rfl rfl) rfl,rfl,minus⟩

private theorem Cursor.write' {w : Word} (a : Cursor s t) (b : Write t u w) :
    Write s u w := by
  have addr : stateAddr t = stateAddr s := congrArg (· + 24) a.frame
  refine ⟨a.regs.trans b.regs (fun _ h => h) (fun _ h => h), b.frame.trans a.frame,
    addr ▸ b.stored, ?_⟩
  intro p h
  rw [b.keep _ (by rw [addr]; exact h), MachineState.getMem, a.mem]
  rfl

/-- A match after exactly n unequal labels. -/
theorem ScanWindow.found (c : ScanWindow im base) (pc : s.pc = loc base 39)
    (valid : Span (s.getReg .x4) 64) {n : Nat} (no : Skipped s n)
    (present : Present s n) (eq : s.getReg .x21 = label s (slot s n)) :
    ∃ t, Steps im s (4*n+9) (4*n+9) t ∧ t.pc = loc base 90 ∧
      Write s t (replaceWord32 (s.getMem (stateAddr s)) 1 ((slot s n + 32).truncate 32)) ∧
      t.getReg .x17 = (if s.getReg .x14 != 0 then slot s n else s.getReg .x20) ∧
      t.getReg .x18 = (if s.getReg .x14 != 0 then s.getReg .x20 else slot s n) := by
  obtain ⟨u, run, here, a, pos⟩ := c.skip pc no
  obtain ⟨v, test, next, b, inc⟩ := c.compare here (by rw [pos, a.limit]; exact present.1)
    (by rw [pos]; exact present.2)
  have hit : u.getReg .x21 = label u (u.getReg .x16) := by
    rw [pos, a.key, label, word, MachineState.getMem, a.mem]
    exact eq
  rw [if_neg (by rw [hit]; simp)] at next
  have both := a.trans b
  obtain ⟨t, choose, destPC, write, left, right⟩ := c.matched next (by rw [both.frame]; exact valid)
  rw [pos] at inc
  rw [both.side, both.draw, inc, BitVec.add_sub_cancel] at left right
  have stored := Cursor.write' both write
  rw [savedWord, stateAddr, both.frame, inc, MachineState.getMem, both.mem] at stored
  exact ⟨t, (run.trans test).trans choose, destPC, stored, left, right⟩

/-- Exhausting n partners, then the advance and the jump back to the seek. -/
theorem ScanWindow.exhausted_range (c : ScanWindow im base) (pc : s.pc = loc base 39)
    (valid : Span (s.getReg .x4) 64) {n : Nat} (no : Skipped s n)
    (endOfRow : (slot s n).ult (s.getReg .x22) = false) :
    ∃ t, Steps im s (4*n+5) (4*n+5) t ∧ t.pc = base ∧ Write s t (incWord s) ∧
      t.getReg .x13 = s.getReg .x13 + 1 := by
  obtain ⟨u, run, here, a, pos⟩ := c.skip pc no
  obtain ⟨v, test, next, b⟩ := c.exhaust here (by rw [past, pos, a.limit, endOfRow]; rfl)
  have both := a.trans b
  obtain ⟨t, step, destPC, write, inc⟩ := c.advance next (by rw [both.frame]; exact valid)
  have stored := Cursor.write' both write
  rw [incWord, stateAddr, both.frame, both.step, MachineState.getMem, both.mem] at stored
  rw [both.step] at inc
  exact ⟨t, (run.trans test).trans step, destPC, stored, inc⟩

/-- The scan from the cursor over n slots: the first match, or exhaustion. -/
theorem ScanWindow.partners (c : ScanWindow im base) (pc : s.pc = loc base 39)
    (frame : Span (s.getReg .x4) 64) (n : Nat) (space : Span (s.getReg .x16) (32*n))
    (endOfRow : (s.getReg .x22).toNat = (s.getReg .x16).toNat + 32*n) :
    ∃ t k, Steps im s k k t ∧ k ≤ 4*n+5 ∧
      ((Skipped s n ∧ t.pc = base ∧ Write s t (incWord s) ∧
          t.getReg .x13 = s.getReg .x13 + 1) ∨
       ∃ i < n, Skipped s i ∧ s.getReg .x21 = label s (slot s i) ∧ t.pc = loc base 90 ∧
         Write s t (replaceWord32 (s.getMem (stateAddr s)) 1 ((slot s i + 32).truncate 32)) ∧
         t.getReg .x17 = (if s.getReg .x14 != 0 then slot s i else s.getReg .x20) ∧
         t.getReg .x18 = (if s.getReg .x14 != 0 then s.getReg .x20 else slot s i)) := by
  classical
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
    obtain ⟨t, run, here, write, left, right⟩ := c.found pc frame prev (present i hi) hit
    exact ⟨t, _, run, by unfold i; omega, .inr ⟨i,hi,prev,hit,here,write,left,right⟩⟩
  · have prev : Skipped s n := fun j hj => ⟨present j hj, fun eq => someHit ⟨j,hj,eq⟩⟩
    have stop : (slot s n).ult (s.getReg .x22) = false := by
      simp [BitVec.ult, addr n le_rfl, endOfRow]
    obtain ⟨t, run, here, write, inc⟩ := c.exhausted_range pc frame prev stop
    exact ⟨t, _, run, le_rfl, .inl ⟨prev,here,write,inc⟩⟩

#print axioms ScanWindow.seg
#print axioms ScanWindow.matched
#print axioms ScanWindow.found
#print axioms ScanWindow.exhausted_range
#print axioms ScanWindow.partners
end Alias29.U2752.LogHeads.Bucket.Site.S11
