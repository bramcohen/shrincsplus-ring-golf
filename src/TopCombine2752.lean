import TopCombineUse
import TopCombineSearch

/-! Execution from old_pair through the saved-record path. The
matched handler and the filter are separate continuation points. -/

namespace Alias29.U2752.TopCombine
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 800000

variable {cb : Bool} {im : Image} {base : Word} {s t u : MachineState}

theorem Stable.kept (a : Stable s t) : RegsPreserved [.x8,.x9,.x13] s t := by
  intro r hr
  cases r <;> first
    | exact a.mode
    | exact a.ptrL
    | exact a.ptrR
    | exact a.kids
    | exact a.left
    | exact a.limit
    | exact a.right
    | exact a.regs _ (by decide)
    | exact absurd hr (by decide)

theorem Stable.used (a : Stable s t) : used t = used s := by
  rw [TopCombine.used, a.regs .x4 (by decide), a.read]; rfl

theorem Stable.room (a : Stable s t) (r : Room s) : Room t := by
  have f := a.regs .x4 (by decide)
  exact ⟨by rw [f]; exact r.frame, by rw [a.used]; exact r.out,
    by rw [a.used, f]; exact r.separate⟩

private theorem store_mem (h : t.mem = s.mem) (p : Word) (v : BitVec 32) :
    (t.setWord32 p v).mem = (s.setWord32 p v).mem := by
  simp only [WordMem.setWord32_eq, MachineState.setMem, MachineState.getMem, h]

theorem Stable.saved {p : Word} (a : Stable s t) (r : Room s) (w : Saved t u p) :
    Saved s u p := by
  apply TopCombine.saved r
  rw [w.mem, inserted, inserted, a.used, a.regs .x4 (by decide)]
  exact store_mem (store_mem a.mem _ _) _ _

/-- Either the ordered pair requires a new record, or the first
matching old record is appended exactly once. -/
theorem oldPairs_shared (c : Flow im base cb) (pc : s.pc = addrAt cb base 335)
    (n : Nat) (space : span (s.getReg .x8) (32*n))
    (last : (s.getReg .x9).toNat = (s.getReg .x8).toNat + 32*n) (r : Room s) :
    ∃ t k, Steps im s k k t ∧ k ≤ 7*n+5 ∧ RegsPreserved [.x8,.x9,.x13] s t ∧
      ((Skipped s n ∧ k = cost s n + 1 ∧ t.pc = addrAt cb base 240 ∧ t.mem = s.mem) ∨
       ∃ i < n, Skipped s i ∧ agrees s (slot s i) ∧
         k = cost s i + 5 + (if moreSpace s then 6 else 7) ∧
         t.pc = addrAt cb base (if moreSpace s then 324 else 351) ∧
         Saved s t (slot s i) ∧ t.getReg .x9 = used s + 4 ∧ t.getReg .x8 = stop s) := by
  obtain ⟨u,k,st,bound,same,miss | hit⟩ := scan_shared c pc n space last
  · exact ⟨u, k, st, by omega, same.kept, .inl ⟨miss.1,miss.2.1,miss.2.2.1,same.mem⟩⟩
  · obtain ⟨i,hi,prev,eq,count,here,pos⟩ := hit
    obtain ⟨t,run,next,regs,w,inc,endPos⟩ := reuse_shared c here (same.room r)
    have limit : stop u = stop s := by
      rw [stop, same.regs .x4 (by decide), same.read]; rfl
    have remaining : moreSpace u = moreSpace s := by
      rw [moreSpace, same.used, limit]; rfl
    rw [remaining] at run next
    rw [limit] at endPos
    rw [same.used] at inc
    rw [pos] at w
    have upper := (bounds s i).2
    refine ⟨t, _, st.trans run, ?_, same.kept.trans regs (fun _ h => h) ?_,
      .inr ⟨i,hi,prev,eq,by rw [count],next,same.saved r w,inc,endPos⟩⟩
    · split <;> omega
    · intro q h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
      tauto

theorem oldPairs (c : Code im base) (pc : s.pc = loc base 335)
    (n : Nat) (space : span (s.getReg .x8) (32*n))
    (last : (s.getReg .x9).toNat = (s.getReg .x8).toNat + 32*n) (r : Room s) :
    ∃ t k, Steps im s k k t ∧ k ≤ 7*n+5 ∧ RegsPreserved [.x8,.x9,.x13] s t ∧
      ((Skipped s n ∧ k = cost s n + 1 ∧ t.pc = loc base 240 ∧ t.mem = s.mem) ∨
       ∃ i < n, Skipped s i ∧ agrees s (slot s i) ∧
         k = cost s i + 5 + (if moreSpace s then 6 else 7) ∧
         t.pc = loc base (if moreSpace s then 324 else 351) ∧
         Saved s t (slot s i) ∧ t.getReg .x9 = used s + 4 ∧ t.getReg .x8 = stop s) :=
  oldPairs_shared c.flow pc n space last r

end Alias29.U2752.TopCombine
