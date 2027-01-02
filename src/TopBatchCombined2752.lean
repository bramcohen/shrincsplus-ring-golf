import TopBatchOutput2752

/-! From full, execute a complete second-pass internal dispatch up
to issuing a new pair, resuming the right scan after reuse, or
returning from filter. No successful execution is an input. -/

namespace Alias29.U2752.TopBatch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopCombine
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 1000000

variable {im : Image} {b : Word} {s t : MachineState} {f a r d m n : Nat}

/-- The lookup state records the incoming memory with COMPLETE set,
the exact child pointers and the half-open range tested by old_pair. -/
inductive InternalExit (b : Word) (s : MachineState) (f a r d m n : Nat) :
    MachineState → Nat → Prop where
  | exhausted {t : MachineState}
      (none : NoRows (prepared (completed s f)) m n)
      (exit : Returned b s t f a r d []) :
      InternalExit b s f a r d m n t ((8*n+6)*m+10 + filterCost s f [])
  | issue {u t : MachineState} {i j : Nat} (look : Lookup s u f a r m n i j)
      (no : Skipped u r) (pc : t.pc = loc b 240)
      (keep : Kept (completed s f) t) (mode : t.getReg .x7 = 2)
      (pair : Pair (completed s f) t m n i j) :
      InternalExit b s f a r d m n t (12+pairCost n i j + (cost u r + 1))
  | resume {u t : MachineState} {i j l : Nat} (look : Lookup s u f a r m n i j)
      (lt : l < r) (prev : Skipped u l) (hit : agrees u (slot u l))
      (more : moreSpace u = true) (pc : t.pc = loc b 324)
      (pair : Pair (completed s f) t m n i j)
      (buf : Buffer s t f a r d (singleton s a l)) :
      InternalExit b s f a r d m n t (12+pairCost n i j + (cost u l + 5 + 6))
  | filled {u t : MachineState} {i j l : Nat} (look : Lookup s u f a r m n i j)
      (lt : l < r) (prev : Skipped u l) (hit : agrees u (slot u l))
      (full : moreSpace u = false) (exit : Returned b s t f a r d (singleton s a l)) :
      InternalExit b s f a r d m n t
        (12+pairCost n i j + (cost u l + 5 + 7) + filterCost s f (singleton s a l))

theorem finish_internal (c : BatchImage im b) (pc : s.pc = loc b 300)
    (mode : s.getReg .x7 ≠ 0) (h : Internal s f a r d) (kids : Lists (prepared (completed s f)) m n) :
    ∃ t k, Steps im s k k t ∧ k ≤ (8*n+6)*m + 7*r + 36 ∧ InternalExit b s f a r d m n t k := by
  obtain ⟨u,k,st,bound,result⟩ := begin_internal c pc mode h kids
  rcases result with ⟨none,time,here,same,flag⟩ | ⟨i,j,look,time,here⟩
  · have buf := empty_buffer h same flag
    obtain ⟨t,run,exit⟩ := return_buffer c here h buf
    have max := filter_bound s f buf.size
    subst k
    exact ⟨t,_,st.trans run,by omega,.exhausted none exit⟩
  · have sep := h.bound
    have room := h.room.2
    have spanOld : span (u.getReg .x8) (32*r) := by
      rw [look.start,span,small (by omega),MEMORY_BYTES]
      exact ⟨h.align,by omega⟩
    have lim : (u.getReg .x9).toNat = (u.getReg .x8).toNat + 32*r := by
      rw [look.start,look.last,small (by omega),small (by omega)]
    obtain ⟨v,l,scan,upper,regs,done⟩ :=
      oldPairs c.combine here r spanOld lim (h.writable look.keep)
    have pair := look.pair.after regs (by decide)
    subst k
    rcases done with ⟨no,cycles,next,mem⟩ | ⟨q,lt,prev,hit,cycles,next,save,_,_⟩
    · have kept : Kept (completed s f) v :=
        ⟨look.keep.regs.trans regs (fun _ e => e) (by decide), mem.trans look.keep.mem⟩
      subst l
      exact ⟨v,_,st.trans scan,by omega,.issue look no next kept
        ((regs _ (by decide)).trans look.mode) pair⟩
    · have buf := reused_buffer h look lt regs save
      cases more : moreSpace u with
      | true =>
        simp only [more, if_true] at cycles next
        subst l
        exact ⟨v,_,st.trans scan,by omega,.resume look lt prev hit more next pair buf⟩
      | false =>
        simp only [more, Bool.false_eq_true, if_false] at cycles next
        obtain ⟨t,run,exit⟩ := return_buffer c next h buf
        have max := filter_bound s f buf.size
        subst l
        exact ⟨t,_,(st.trans scan).trans run,by omega,.filled look lt prev hit more exit⟩

end Alias29.U2752.TopBatch
