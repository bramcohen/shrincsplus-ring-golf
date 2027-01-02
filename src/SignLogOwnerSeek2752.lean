import SignLogBranch2752
import SignLogTransport2752
import SignOwnerSeek

/-! Seek, batch dispatch and partner selection for all three owner
heights. The owner full and matched labels are 150 and 90 instructions
from seek. The capped scan call is at 38, just before the partner loop. -/

namespace Alias29.U2752.SignerLog.OwnerDispatch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopSeek
open OwnerSeek (Site)
set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 3600000

variable {base : Word} {s : MachineState}

/-- Include both successors of the old branch at the full handler.
A six-step path through it cannot finish at the join or the tip. -/
private def window (base : Word) :=
  ownerCode ++ (Signer.image.code.drop (idx base + 65)).take 91

private theorem old (site : Site base) : CodeAt Signer.image base (window base) := by
  cases site <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

/-- The 65-word owner block now calls the cap helper at index 38.
The displacement to 0x3c18 depends on the tree height. -/
def capped (base : Word) := ownerCode.set 38
  (if base = 0x7798 then 0xbe8fc0ef else if base = 0x7f7c then 0xc05fb0ef else 0xba0fb0ef)

theorem shared (site : Site base) :
    CodeAt image base (capped base) ∧
    (capped base)[38]?.bind (fun w => (decodeInstruction w).bind classify) =
      some (.jal .x1 (0x3c18 - loc base 38)) := by
  cases site <;> exact ⟨CodeAt.of_take (by decide) (by decide) (by decide) rfl,rfl⟩

theorem seek (site : Site base) (pc : s.pc = base) (span : Span (s.getReg .x4) 64) :
    ∃ t, Steps image s (seekCost s) (seekCost s) t ∧ t.pc = loc base (OwnerSeek.seekPC s) ∧
      t.getReg .x4 = s.getReg .x4 ∧ Kept s t := by
  obtain ⟨t,steps,out⟩ := site.seek pc span
  refine ⟨t,Branch.transfer (old site) (shared site).1 steps out.1 ?_,out⟩
  rw [pc]
  unfold seekCost OwnerSeek.seekPC
  split_ifs <;> cases site <;> decide +kernel

theorem batch_draw (site : Site base) (pc : s.pc = loc base 55)
    (p : Span (s.getReg .x8) 64) (d : Span (s.getReg .x9) 64) :
    let k := if done s then 9 else 10
    ∃ t, Steps image s k k t ∧ t.pc = loc base (if done s then 150 else 24) ∧
      Row s t ∧ t.getReg .x16 = startAt s .x8 ∧ t.getReg .x20 = total s := by
  obtain ⟨t,steps,out⟩ := site.batch_draw pc p d
  refine ⟨t,Branch.transfer (old site) (shared site).1 steps out.1 ?_,out⟩
  rw [pc]
  split <;> cases site <;> decide +kernel

theorem matched (site : Site base) : Matched image base 90 := by
  intro s pc valid
  obtain ⟨t,steps,out⟩ := site.matched pc valid
  refine ⟨t,Branch.transfer (old site) (shared site).1 steps out.1 ?_,out⟩
  rw [pc]
  cases site <;> decide +kernel

/-- Use determinism of ordinary steps to remove a known prefix. -/
private theorem suffix {im : Image} {t u : MachineState} {k c n d r : Nat}
    (first : Steps im s k c u) (run : Steps im s n d t) (len : n = k+r) (cost : d = c+r) :
    Steps im u r r t := by
  induction first generalizing n d with
  | refl => exact run.of_eq (by omega) (by omega)
  | @step s v u i k c fetch exec rest ih =>
    cases run with
    | refl => omega
    | @step _ v' _ i' _ _ fetch' exec' tail =>
      rw [fetch] at fetch'
      cases Option.some.inj fetch'
      rw [exec] at exec'
      cases Option.some.inj exec'
      exact ih tail (by omega) (by omega)

/-- Each skipped slot returns to 39 in four steps. Check that loop
once and the final match or exhaustion separately. -/
private theorem partner_steps (site : Site base) (pc : s.pc = loc base 39)
    {n : Nat} (no : Skipped s n) {k : Nat} {t : MachineState} {exitPC : Word}
    (run : Steps Signer.image s (4*n+k) (4*n+k) t) (finish : t.pc = exitPC)
    (check : Branch.covers base (window base) (capped base) exitPC k true (loc base 39)) :
    Steps image s (4*n+k) (4*n+k) t := by
  induction n generalizing k t exitPC with
  | zero =>
    rw [Nat.mul_zero,Nat.zero_add] at run ⊢
    exact Branch.transfer (old site) (shared site).1 run finish (by rw [pc]; exact check)
  | succ n ih =>
    obtain ⟨u,pre,here,_⟩ := site.shared.skip pc no
    have tail := Branch.transfer (old site) (shared site).1 (suffix pre run rfl rfl) finish
      (by rw [here]; exact check)
    rw [Nat.mul_succ] at pre ⊢
    have first := ih (fun i hi => no i (by omega)) pre here (by cases site <;> decide +kernel)
    exact first.trans tail

/-- Partner scan from the current cursor. The first equal label wins.
The same cost bound covers an empty or exhausted row. -/
theorem partners (site : Site base) (pc : s.pc = loc base 39)
    (frame : Span (s.getReg .x4) 64) (n : Nat) (space : Span (s.getReg .x16) (32*n))
    (endOfRow : (s.getReg .x22).toNat = (s.getReg .x16).toNat + 32*n) :
    ∃ t k, Steps image s k k t ∧ k ≤ 4*n+5 ∧
      ((Skipped s n ∧ t.pc = base ∧ Write s t (incWord s)) ∨
       ∃ i < n, Skipped s i ∧ s.getReg .x21 = label s (slot s i) ∧ t.pc = loc base 90 ∧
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
    obtain ⟨t, path, here, write, left, right⟩ :=
      site.shared.found site.matched pc frame prev (present i hi) hit
    have run := partner_steps site pc prev path here (by cases site <;> decide +kernel)
    exact ⟨t, _, run, by unfold i; omega, .inr ⟨i,hi,prev,hit,here,write,left,right⟩⟩
  · have prev : Skipped s n := fun j hj => ⟨present j hj, fun eq => someHit ⟨j,hj,eq⟩⟩
    have stop : (slot s n).ult (s.getReg .x22) = false := by
      simp [BitVec.ult, addr n le_rfl, endOfRow]
    obtain ⟨t, path, here, write, _⟩ := site.shared.exhausted_range pc frame prev stop
    have run := partner_steps site pc prev path here (by cases site <;> decide +kernel)
    exact ⟨t, _, run, le_rfl, .inl ⟨prev,here,write⟩⟩

/-- A root with no pending cursor descends to the first left child.
The frame addresses here are the signer's owner heap addresses. -/
theorem initial_root (site : Site base) (pc : s.pc = base)
    (ptr : s.getReg .x4 = 0x101040) (ref : s.getReg .x6 = 0x101040)
    (mode : s.getReg .x7 = 0) (left : s.getWord32 (0x101040 + 16) = 0x101080)
    (step : s.getWord32 (0x101040 + 24) = 0) (cur : s.getWord32 (0x101040 + 28) = 0) :
    ∃ t, Steps image s 13 13 t ∧ t.pc = base ∧ t.getReg .x4 = 0x101080 ∧ Kept s t := by
  let a := out base 0 rootTest.res s
  have start : Steps Signer.image s 1 1 a := site.shared.segment rootTest rfl (by decide) rfl
    (by rw [loc, Nat.mul_zero, BitVec.add_zero]; exact pc) trivial
  have here : a.pc = loc base (if root s then 6 else 1) :=
    branch 0x1018 0x1004 rfl (by decide) (by decide)
  rw [if_pos (show root s = true by rw [root,ptr,ref,beq_self_eq_true])] at here
  have keep : Kept s a := kept rfl rfl
  obtain ⟨t,run,next,pos,after⟩ := site.shared.first_child here
    (show a.getReg .x4 = 0x101040 from ptr) mode (by unfold Span; decide) left step cur
  have first := Branch.transfer (old site) (shared site).1 start here
    (by rw [pc]; cases site <;> decide +kernel)
  have rest := Branch.transfer (old site) (shared site).1 run next
    (by rw [here]; cases site <;> decide +kernel)
  exact ⟨t,first.trans rest,next,pos,keep.trans after⟩

#print axioms shared
#print axioms seek
#print axioms batch_draw
#print axioms matched
#print axioms partners
#print axioms initial_root
end Alias29.U2752.SignerLog.OwnerDispatch
