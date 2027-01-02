import SignOwnerOfferRun
import OwnerBatchSkip2752

/-! Second-pass root dispatch at all three owner heights. The
old-pair check does not affect the HT0 query, the count table or
the observable decision. -/
namespace Alias29.U2752.Signer.Scan.Stores.OwnerOffer.Callback
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopSeek (loc Span)
open RingRows (Run)
open OwnerBatch (skipCost skipped skipClob)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

variable {h : Tree} {s u t : MachineState} {a : BitVec 256}

theorem batch_site (h : Tree) : OwnerMatched.Site h.seek 90 :=
  .owner (by cases h with
    | four => exact .four
    | five => exact .five
    | six => exact .six)

theorem batch_offer (h : Tree) : loc h.seek (90+144) = h.base := by cases h <;> rfl

theorem batch_right (h : Tree) : loc h.seek (90+85) = h.rightOut := by cases h <;> rfl

private theorem batch_regs (keep : RegsPreserved skipClob s u) : regs u = regs s := by
  unfold regs
  simp only [keep .x4 (by decide),keep .x6 (by decide),keep .x7 (by decide),
    keep .x17 (by decide),keep .x18 (by decide),keep .x26 (by decide),keep .x27 (by decide),
    keep .x28 (by decide),keep .x29 (by decide),keep .x30 (by decide),keep .x31 (by decide)]

private theorem batch_query (keep : RegsPreserved skipClob s u) (mem : u.mem = s.mem) :
    query u = query s := by
  have same : words u = words s := by
    funext i
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | _+6 =>
      simp only [words,MachineState.getMem,mem,keep .x17 (by decide),keep .x18 (by decide)]
  rw [query,query,same]

private theorem batch_count (mem : u.mem = s.mem) : count u = count s := by
  unfold count MachineState.getWord32 MachineState.getMem
  rw [mem]

/-- The completed offer describes the same query, counter and saved
registers even when viewed from before the two prefix tests. -/
private theorem Done.test (done : Done h u t a)
    (keep : RegsPreserved skipClob s u) (mem : u.mem = s.mem) :
    Done h s t a := by
  have rg := batch_regs keep
  have cnt := batch_count mem
  have draw : drawn u a ↔ drawn s a := by
    simp only [drawn,MachineState.getMem,mem]
  have pad : u.getMem 0x18f8 = s.getMem 0x18f8 := congrFun mem _
  have same : status u a = status s a := by
    unfold status
    by_cases d : drawn s a
    · rw [if_pos (draw.mpr d),if_pos d,pad]
    · rw [if_neg (fun x => d (draw.mp x)),if_neg d]
  refine ⟨?_,done.base,done.snapshot.trans rg,?_,?_,done.debit.trans (by rw [cnt]),
    fun x hx ne => (done.frame x hx ne).trans (congrFun mem _)⟩
  · cases done.exit with
    | stop four back => exact .stop (same.symm.trans four) back
    | last no last back => exact .last (same.symm.trans no) (by rw [← cnt]; exact last) back
    | resume no more go =>
      refine .resume (same.symm.trans no) (by rw [← cnt]; exact more)
        ⟨?_,go.ctrl,go.hash,go.src,go.len,go.dst,go.pos.trans (congrFun mem _)⟩
      rw [go.pc,rg]
    | veto yes bad back =>
      exact .veto (same.symm.trans yes) (by unfold Veto; rw [← rg]; exact bad) back
    | select yes good back children =>
      refine .select (same.symm.trans yes) (by unfold Veto; rw [← rg]; exact good) back ?_
      unfold Children at children
      simp only [rg,MachineState.getMem,mem] at children
      exact children
  · rw [done.pad]
    unfold refusals
    simp only [draw,pad]
  · exact fun yes => done.output (draw.mpr yes)

/-- A paid second-pass offer either returns to its owner caller with
the screen result or resumes right_out. The first-pass twin veto
cannot fire. -/
theorem Done.second (done : Done h s t a) (mode : s.getReg .x7 ≠ 0) :
    (status s a = 4 ∧ Back h t 4) ∨
    (status s a = 0 ∧ count t = 0 ∧ Back h t 0) ∨
    (status s a = 1 ∧ Back h t 1 ∧ Children s (regs s) t) ∨
    (status s a = 0 ∧ count t ≠ 0 ∧ Resume h s t ∧ t.pc = h.rightOut) := by
  cases done.exit with
  | stop four back => exact .inl ⟨four,back⟩
  | last no last back => exact .inr (.inl ⟨no,done.debit.trans last,back⟩)
  | select yes _ back children => exact .inr (.inr (.inl ⟨yes,back,children⟩))
  | veto _ bad _ => exact absurd bad.1 mode
  | resume no more go =>
    have pass : (regs s).pass ≠ 0 := mode
    exact .inr (.inr (.inr ⟨no,by rw [done.debit]; exact more,go,
      go.pc.trans (if_neg pass)⟩))

/-- Cost and callback outcomes from the joint root test. Even after
a paid query, the snapshot and table survive. -/
inductive Dispatch (h : Tree) (s t : MachineState) (a : BitVec 256) : Nat → Nat → Prop where
  | old (skip : skipped s = true) (pc : t.pc = h.rightOut)
      (keep : RegsPreserved skipClob s t) (mem : t.mem = s.mem) :
      Dispatch h s t a (skipCost s) 0
  | empty (fresh : skipped s = false) (none : count s = 0)
      (back : Back h t 0) (mem : t.mem = s.mem) :
      Dispatch h s t a (skipCost s + 5) 0
  | paid {c : Nat} (fresh : skipped s = false) (more : count s ≠ 0)
      (done : Done h s t a) (mode : s.getReg .x7 ≠ 0)
      (miss : ¬ drawn s a → c ≤ skipCost s + 267)
      (hit : drawn s a → c ≤ skipCost s + 3694 + 20*(OfferZero.selected (index a)).1) :
      Dispatch h s t a c 1

theorem Dispatch.debit {b c : Nat} (out : Dispatch h s t a c b) :
    (count t).toNat + b = (count s).toNat := by
  cases out with
  | old _ _ _ mem | empty _ _ _ mem => rw [batch_count mem,Nat.add_zero]
  | paid _ more done _ _ _ =>
    have le : 1 ≤ (count s).toNat := by
      apply Nat.pos_of_ne_zero
      intro e
      exact more (BitVec.eq_of_toNat_eq e)
    rw [done.debit,BitVec.toNat_sub_of_le (show (1 : BitVec 32) ≤ count s from le),
      show (1 : BitVec 32).toNat = 1 from rfl]
    omega

theorem Dispatch.frame {b c : Nat} (out : Dispatch h s t a c b) (x : Word)
    (away : Away x) (ne : x ≠ 0x2008) : t.getMem x = s.getMem x := by
  cases out with
  | old _ _ _ mem | empty _ _ _ mem => exact congrFun mem x
  | paid _ _ done _ _ _ => exact done.frame x away ne

/-- Return to the caller with a definite status or continue the
right scan. A paid continuation restores the packet position and
has at least one offer slot left. -/
theorem Dispatch.next {b c : Nat} (out : Dispatch h s t a c b)
    (ctrl : s.getReg .x3 = 0x100000) :
    Back h t 0 ∨ Back h t 4 ∨ (Back h t 1 ∧ Children s (regs s) t) ∨
      (t.pc = h.rightOut ∧ t.getReg .x3 = 0x100000 ∧
        ((skipped s = true ∧ b = 0) ∨
         (skipped s = false ∧ b = 1 ∧ count t ≠ 0 ∧ t.getMem 0x2008 = s.getMem 0x100008))) := by
  cases out with
  | old skip pc keep _ =>
    exact .inr (.inr (.inr ⟨pc,(keep _ (by decide)).trans ctrl,.inl ⟨skip,rfl⟩⟩))
  | empty _ _ back _ => exact .inl back
  | paid fresh _ done mode _ _ =>
    rcases done.second mode with stop|last|select|resume
    · exact .inr (.inl stop.2)
    · exact .inl last.2.2
    · exact .inr (.inr (.inl select.2))
    obtain ⟨_,more,go,pc⟩ := resume
    exact .inr (.inr (.inr ⟨pc,go.ctrl,.inr ⟨fresh,rfl,more,go.pos⟩⟩))

private theorem cost_le (s : MachineState) : skipCost s ≤ 15 := by
  unfold skipCost
  split_ifs <;> decide

/-- All three owner sites from an equal-label root pair. No extra
queries are needed for the old-pair or empty-counter branches. -/
theorem equal_root (pc : s.pc = loc h.seek (90+93))
    (root : s.getReg .x4 = s.getReg .x6) (mode : s.getReg .x7 ≠ 0)
    (ctrl : s.getReg .x3 = 0x100000) (ra : s.getMem 0x100000 = h.link)
    (base : s.getReg .x2 = 0x18d0) (frame : Span (s.getReg .x6) 64)
    (kids : Span (s.getReg .x28) 128)
    (valid : skipped s = false → count s ≠ 0 → Pair (regs s))
    (tab : OfferZero.Table s) (hash : Hash) :
    ∃ t d c b, Run hash s t b ∧ Dispatch h s t (hash (query s)) c b ∧ d ≤ c ∧ c ≤ 12408 ∧
      t.getReg .x2 = 0x18d0 ∧ regs t = regs s ∧ OfferZero.Table t ∧
      ∀ fuel, evalWithAnswerFn hash (Riscv.execute image (fuel+d) s) =
        (evalWithAnswerFn hash (Riscv.execute image fuel t)).charge c b := by
  obtain ⟨u,e,go,keep,mem⟩ := OwnerBatch.root_pair (batch_site h) pc root frame kids
  have state := (keep .x2 (by decide)).trans base
  have rg := batch_regs keep
  have bound := cost_le s
  have table : OfferZero.Table u := by
    intro k hk j hj
    rw [show u.getMem (OfferZero.ptr k j) = s.getMem (OfferZero.ptr k j) from congrFun mem _]
    exact tab _ hk _ hj
  by_cases old : skipped s = true
  · rw [if_pos old,batch_right] at go
    exact ⟨u,_,_,_,.steps e,.old old go keep mem,Nat.le_refl _,by omega,state,rg,table,
      fun fuel => by rw [e.execute,evalWithAnswerFn_map]⟩
  have fresh : skipped s = false := Bool.eq_false_iff.mpr old
  rw [if_neg old,batch_offer] at go
  have control := (keep .x3 (by decide)).trans ctrl
  have link : u.getMem 0x100000 = h.link := (congrFun mem _).trans ra
  by_cases none : count s = 0
  · obtain ⟨t,step,atLink,zero,b,g,m⟩ := exhausted go control link ((batch_count mem).trans none)
    refine ⟨t,_,_,_,.steps (e.trans step),.empty fresh none ⟨atLink,zero⟩ (m.trans mem),Nat.le_refl _,by omega,
      b.trans state,g.trans rg,?_,fun fuel => by rw [(e.trans step).execute,evalWithAnswerFn_map]⟩
    intro k hk j hj
    rw [show t.getMem (OfferZero.ptr k j) = u.getMem (OfferZero.ptr k j) from congrFun m _]
    exact table _ hk _ hj
  have pair : Pair (regs u) := by rw [rg]; exact valid fresh none
  obtain ⟨t,d,c,paid,done,le,high,miss,hit,run'⟩ := issued_bounded go control link state
    (by rw [batch_count mem]; exact none) pair table hash
  rw [batch_query keep mem] at done miss hit
  have drawn_eq : drawn u (hash (query s)) ↔ drawn s (hash (query s)) := by
    simp only [drawn,MachineState.getMem,mem]
  have fast : skipCost s ≤ 14 := by
    cases x : OwnerBatch.newLeft s <;> cases y : OwnerBatch.newRight s <;>
      simp [skipped,skipCost,x,y] at fresh ⊢
  have out := done.test keep mem
  refine ⟨t,d+skipCost s,skipCost s+c,1,.trans (.steps e) paid,
    .paid fresh none out mode (fun no => ?_) (fun yes => ?_),by omega,by omega,
    out.base,out.snapshot,out.table tab,?_⟩
  · have := miss (fun x => no (drawn_eq.mp x))
    omega
  · have := hit (drawn_eq.mpr yes)
    omega
  intro fuel
  rw [← Nat.add_assoc,e.execute,evalWithAnswerFn_map,run',charge_charge]

end Alias29.U2752.Signer.Scan.Stores.OwnerOffer.Callback
