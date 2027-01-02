import SignOwnerRootSearch

/-! Execute one owner search and the resulting offer or miss.
The continuation carries the same inputs as the original search
and exactly one fewer slot in the 32-bit offer counter. -/
namespace Alias29.U2752.Signer.Scan.Stores.OwnerOffer.Batch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open TopCombine (Kept)
open RingRows (Run)
open Callback (Back Done)
set_option autoImplicit false
set_option maxRecDepth 13000
set_option maxHeartbeats 1300000

variable {s t u : MachineState} {h : Tree} {q : Hash} {b : Nat}

structure Control (h : Tree) (s : MachineState) : Prop where
  ctrl : s.getReg .x3 = 0x100000
  link : s.getMem 0x100000 = h.link
  state : s.getReg .x2 = 0x18d0
  table : OfferZero.Table s

theorem Control.move (c : Control h s) (w : Kept s t) : Control h t := by
  refine ⟨(w.regs _ (by decide)).trans c.ctrl,(congrFun w.mem _).trans c.link,
    (w.regs _ (by decide)).trans c.state,?_⟩
  unfold OfferZero.Table MachineState.getMem
  rw [w.mem]
  exact c.table

theorem Control.resume {a : BitVec 256} (c : Control h s) (done : Done h s t a)
    (go : Callback.Resume h s t) : Control h t :=
  ⟨go.ctrl,(done.frame _ (by unfold Callback.Away Outside; decide) (by decide)).trans c.link,
    done.base,done.table c.table⟩

/-- Keep the intermediate offer state and its actual HASH answer so
terminal and resumed paths can use the callback frame directly. -/
inductive Progress (h : Tree) (q : Hash) (s t : MachineState) : Nat → Prop where
  | miss (u : MachineState) (search : Run q s u 0) (kept : Kept s u)
      (site : u.pc = h.pc 55 ∨ (Candidate h u ∧ count u = 0))
      (run : Run q u t 0) (back : Back h t 0) (base : t.getReg .x2 = u.getReg .x2)
      (mem : t.mem = u.mem) : Progress h q s t 0
  | paid (u : MachineState) (search : Run q s u 0) (kept : Kept s u)
      (site : Candidate h u) (more : count u ≠ 0)
      (run : Run q u t 1) (done : Done h u t (q (query u))) : Progress h q s t 1

theorem Progress.debit (out : Progress h q s t b) :
    (count t).toNat + b = (count s).toNat := by
  cases out with
  | miss u _ keep _ _ _ _ mem =>
    unfold count MachineState.getWord32 MachineState.getMem
    rw [mem,keep.mem,Nat.add_zero]
  | paid u _ keep _ more _ done =>
    have equal : count u = count s := by
      unfold count MachineState.getWord32 MachineState.getMem
      rw [keep.mem]
    have le : 1 ≤ (count u).toNat := by
      apply Nat.pos_of_ne_zero
      intro e
      exact more (BitVec.eq_of_toNat_eq e)
    rw [done.debit,BitVec.toNat_sub_of_le (show (1 : BitVec 32) ≤ count u from le),
      show (1 : BitVec 32).toNat = 1 from rfl,← equal]
    omega

theorem Progress.next (out : Progress h q s t b) (c : Control h s) :
    Back h t 0 ∨ Back h t 4 ∨ Back h t 1 ∨
      (b = 1 ∧ count t ≠ 0 ∧ Control h t ∧ Ready h t) := by
  cases out with
  | miss _ _ _ _ _ back _ _ => exact .inl back
  | paid u _ kept site _ _ done =>
    obtain ⟨_,_,_,cur⟩ := site.cursor
    have mode : u.getReg .x7 ≠ 0 := by rw [cur.mode]; decide
    rcases done.second mode with stop|last|select|⟨_,more,go,_⟩
    · exact .inr (.inl stop.2)
    · exact .inl last.2.2
    · exact .inr (.inr (.inl select.2.1))
    exact .inr (.inr (.inr ⟨rfl,more,(c.move kept).resume done go,site.resume done go⟩))

theorem progress (w : Ready h s) (c : Control h s) (hash : Hash) :
    ∃ t b, Run hash s t b ∧ Progress h hash s t b := by
  obtain ⟨u,pre,keep,out⟩ := search w hash
  have start := c.move keep
  rcases out with offered|miss
  · by_cases none : count u = 0
    · obtain ⟨t,e,back,base,_,mem⟩ := Callback.unpaid offered.pc start.ctrl start.link none hash
      exact ⟨t,0,pre.trans e,.miss u pre keep (.inr ⟨offered,none⟩) e back base mem⟩
    obtain ⟨t,e,done⟩ := Callback.issued offered.pc start.ctrl start.link start.state
      none offered.pair start.table hash
    exact ⟨t,1,pre.trans e,.paid u pre keep offered none e done⟩
  obtain ⟨t,e,back,base,_,mem⟩ := Callback.missed miss start.ctrl start.link hash
  exact ⟨t,0,pre.trans e,.miss u pre keep (.inl miss) e back base mem⟩

theorem Progress.frame (out : Progress h q s t b) (x : Word)
    (away : Callback.Away x) (ne : x ≠ 0x2008) : t.getMem x = s.getMem x := by
  cases out with
  | miss _ _ keep _ _ _ _ mem => exact congrFun (mem.trans keep.mem) x
  | paid _ _ keep _ _ _ done => exact (done.frame x away ne).trans (congrFun keep.mem x)

/-- A whole second pass returns to the owner caller. Every continuation
consumes one counter unit. The remaining count plus the actual query
blocks equals the starting count. -/
theorem finish {s : MachineState} (w : Ready h s) (c : Control h s) (hash : Hash) :
    ∃ t b, Run hash s t b ∧ (count t).toNat + b = (count s).toNat ∧
      (∀ x, Callback.Away x → x ≠ 0x2008 → t.getMem x = s.getMem x) ∧
      (Back h t 0 ∨ Back h t 4 ∨ Back h t 1) := by
  obtain ⟨u,b,e,out⟩ := progress w c hash
  have debit := out.debit
  rcases out.next c with miss|stop|pick|⟨paid,_,ctrl,next⟩
  · exact ⟨u,b,e,debit,out.frame,.inl miss⟩
  · exact ⟨u,b,e,debit,out.frame,.inr (.inl stop)⟩
  · exact ⟨u,b,e,debit,out.frame,.inr (.inr pick)⟩
  obtain ⟨t,k,run,eq,mem,back⟩ := finish next ctrl hash
  exact ⟨t,b+k,e.trans run,by omega,
    fun x hx ne => (mem x hx ne).trans (out.frame x hx ne),back⟩
termination_by (count s).toNat
decreasing_by omega

end Alias29.U2752.Signer.Scan.Stores.OwnerOffer.Batch
