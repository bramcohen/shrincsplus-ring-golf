import SignLowerSeek
import WordMem
import SignLogTransport2752

/-! Lower partner search in the log signer. At the partner test a miss
costs 4*n+5, while the first match at offset i costs 4*i+9, including
the cursor update and the jump to the layer-specific matched code. -/
namespace Alias29.U2752.SignerLog.Partner
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopSeek
open LowerSeek (Site matchedIndex slice Entry Control control_of_write)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

variable {base : Word} {s t : MachineState} {i n : Nat} {r : Result}

private theorem run (mid : CodeAt image base middleCode)
    (exec : symRun {} (slice i n) 0x1000 n = some r)
    (indep : allPcIndep (slice i n) = true) (bound : i+n ≤ 65)
    (pc : s.pc = loc base i) (valid : r.obligs s) :
    Steps image s r.steps r.cycles (out base i r s) :=
  symRun_reloc exec indep (CodeAt.sub mid i n bound) s pc valid

private theorem middle (mid : CodeAt image base middleCode) :
    Matched image base 115 := by
  intro s pc valid
  let a := out base 43 putCursor.res s
  have shared : Shared image base := .inr (.inr mid)
  have saved : Steps image s 2 2 a := shared.segment putCursor rfl (by decide) rfl pc (by
    simp only [Result.obligs,putCursor.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
    exact ⟨valid.1,valid.load 28 (by decide) (by decide)⟩)
  have ap : a.pc = loc base (if s.getReg .x14 != 0 then 48 else 45) :=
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
    have choice := run mid LowerSeek.right rfl (by decide) ap trivial
    exact ⟨_,saved.trans choice,dest (x := 0x110c) rfl (by decide),
      carry _ (kept rfl rfl) rfl,minus,rfl⟩
  · rw [if_neg side] at ap
    rw [if_neg side,if_neg side]
    have choice := run mid LowerSeek.left rfl (by decide) ap trivial
    exact ⟨_,saved.trans choice,dest (x := 0x1118) rfl (by decide),
      carry _ (kept rfl rfl) rfl,rfl,minus⟩

theorem layout (site : Site base) :
    Shared image base ∧ Matched image base (matchedIndex base) := by
  rcases site.either with rfl | ⟨ne,_⟩
  · have block : CodeAt image 0x3954 TopSeek.code :=
      CodeAt.of_take (by decide) (by decide) (by decide) rfl
    exact ⟨.inl block,fun pc good => TopSeek.matched block pc good⟩
  have block : CodeAt image base middleCode := by
    cases site
    · exact (ne rfl).elim
    all_goals exact CodeAt.of_take (by decide) (by decide) (by decide) rfl
  rw [matchedIndex,if_neg ne]
  exact ⟨.inr (.inr block),middle block⟩

/-- Exit on the first equal label, or advance the STEP on exhaustion.
Both paths preserve all memory outside the frame's STEP/CUR word. -/
def Exit (base : Word) (s t : MachineState) (n k : Nat) : Prop :=
  (Skipped s n ∧ k = 4*n+5 ∧ t.pc = base ∧ Write s t (incWord s) ∧
    t.getReg .x13 = s.getReg .x13 + 1) ∨
  ∃ i < n, Skipped s i ∧ s.getReg .x21 = label s (slot s i) ∧ k = 4*i+9 ∧
    t.pc = loc base (matchedIndex base) ∧
    Write s t (replaceWord32 (s.getMem (stateAddr s)) 1 ((slot s i + 32).truncate 32)) ∧
    t.getReg .x17 = (if s.getReg .x14 != 0 then slot s i else s.getReg .x20) ∧
    t.getReg .x18 = (if s.getReg .x14 != 0 then s.getReg .x20 else slot s i) ∧
    Entry (t.getReg .x17) ∧ Entry (t.getReg .x18)

private theorem slot_nat (space : Span (s.getReg .x16) (32*n)) (i : Nat) (hi : i ≤ n) :
    (slot s i).toNat = (s.getReg .x16).toNat + 32*i := by
  have bound := space.2
  unfold MEMORY_BYTES at bound
  rw [slot,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : 32*i < 2^64),
    Nat.mod_eq_of_lt (by omega)]

theorem search (site : Site base) (pc : s.pc = loc base 39)
    (lo : 0x92000 ≤ (s.getReg .x4).toNat) (upper : (s.getReg .x4).toNat + 64 ≤ 0xb2000)
    (aligned : (s.getReg .x4).toNat % 8 = 0)
    (draw : Entry (s.getReg .x20)) (start : 0x80000 ≤ (s.getReg .x16).toNat)
    (n : Nat) (space : Span (s.getReg .x16) (32*n))
    (endOfRow : (s.getReg .x22).toNat = (s.getReg .x16).toNat + 32*n) :
    ∃ t k, Steps image s k k t ∧ k ≤ 4*n+5 ∧ Control s t ∧ Exit base s t n k := by
  obtain ⟨c,choosePair⟩ := layout site
  have frame : Span (s.getReg .x4) 64 := ⟨aligned,by unfold MEMORY_BYTES; omega⟩
  have addr := slot_nat space
  obtain ⟨align, bound⟩ := space
  unfold MEMORY_BYTES at bound
  have present (i : Nat) (hi : i < n) : Present s i := by
    simp only [Present, BitVec.ult, decide_eq_true_eq, Span, MEMORY_BYTES, addr i hi.le]
    omega
  by_cases someHit : ∃ i < n, s.getReg .x21 = label s (slot s i)
  · let i := Nat.find someHit
    obtain ⟨hi, hit⟩ := Nat.find_spec someHit
    have prev : Skipped s i := fun j hj =>
      ⟨present j (lt_trans hj hi), fun eq => Nat.find_min someHit hj ⟨lt_trans hj hi,eq⟩⟩
    obtain ⟨t, run, here, write, left, right⟩ := c.found choosePair pc frame prev (present i hi) hit
    have entry : Entry (slot s i) := by
      unfold Entry
      rw [addr i hi.le]
      omega
    refine ⟨t,_,run,by omega,control_of_write write lo upper,
      .inr ⟨i,hi,prev,hit,rfl,here,write,left,right,?_⟩⟩
    rw [left,right]
    split
    · exact ⟨entry,draw⟩
    · exact ⟨draw,entry⟩
  · have prev : Skipped s n := fun j hj => ⟨present j hj, fun eq => someHit ⟨j,hj,eq⟩⟩
    have stop : (slot s n).ult (s.getReg .x22) = false := by
      simp [BitVec.ult,addr n le_rfl,endOfRow]
    obtain ⟨t,run,here,write,inc⟩ := c.exhausted_range pc frame prev stop
    exact ⟨t,_,run,le_rfl,control_of_write write lo upper,.inl ⟨prev,rfl,here,write,inc⟩⟩

def stepWord (s : MachineState) := extractWord32 (s.getMem (stateAddr s)) 0
def cursor (s : MachineState) := extractWord32 (s.getMem (stateAddr s)) 1

open WordMem

/-- CUR may equal the end of the row on a last-slot match. It still
advances by 32 bytes and the stored STEP remains unchanged. -/
theorem Exit.position {k : Nat} (e : Exit base s t n k)
    (space : Span (s.getReg .x16) (32*n))
    (endOfRow : (s.getReg .x22).toNat = (s.getReg .x16).toNat + 32*n) :
    (t.pc = base ∧ Skipped s n ∧ k = 4*n+5 ∧
      stepWord t = (s.getReg .x13 + 1).truncate 32 ∧ cursor t = 0) ∨
    ∃ i < n, t.pc = loc base (matchedIndex base) ∧ Skipped s i ∧
      s.getReg .x21 = label s (slot s i) ∧ k = 4*i+9 ∧ stepWord t = stepWord s ∧
      (cursor t).toNat = (s.getReg .x16).toNat + 32*(i+1) ∧
      (cursor t).toNat ≤ (s.getReg .x22).toNat ∧
      ((cursor t).toNat = (s.getReg .x22).toNat ↔ i+1 = n) := by
  rcases e with ⟨skip,cost,pc,w,_⟩ | ⟨i,lt,skip,hit,cost,pc,w,_⟩
  · have eq : stateAddr t = stateAddr s := congrArg (· + 24) w.frame
    left
    rw [stepWord,cursor,eq,w.stored,incWord,(extractWord32_replaceWord32_other _ _).2,
      (extractWord32_replaceWord32_same _ _).1,(extractWord32_replaceWord32_same _ _).2]
    exact ⟨pc,skip,cost,rfl,rfl⟩
  · have eq : stateAddr t = stateAddr s := congrArg (· + 24) w.frame
    right
    refine ⟨i,lt,pc,skip,hit,cost,?_,?_⟩
    · rw [stepWord,stepWord,eq,w.stored,(extractWord32_replaceWord32_other _ _).2]
    · have bound := space.2
      unfold MEMORY_BYTES at bound
      rw [cursor,eq,w.stored,(extractWord32_replaceWord32_same _ _).2,
        BitVec.truncate_eq_setWidth,BitVec.toNat_setWidth,BitVec.toNat_add,
        slot_nat space i lt.le,show (32 : Word).toNat = 32 by rfl]
      omega

#print axioms Exit.position
#print axioms layout
#print axioms search
end Alias29.U2752.SignerLog.Partner
