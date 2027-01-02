import LeafRetainedGroup

/-! Every live mark in every HT3 leaf is present at the caller's
packet setup. The interval contains 412 * 945 consecutive slots. -/

namespace Alias29.U2752.Retained
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark LeafAll
set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 1250000

variable {s u t : MachineState} {g n : Nat} {h : Hash} {seed : BitVec 128}

theorem groups (q : Groups .sign h seed g s t) (stop : g+n = 34) :
    Range h s t (945*(12*g)) 389340 (Fold.total (partSteps .sign) g (n+1)) := by
  induction q generalizing n with
  | last x =>
    have eq : n = 0 := by omega
    subst n
    exact part x
  | @next g a b c t hg x _ ih =>
    cases n with
    | zero => omega
    | succ n =>
      have saved := part x
      rw [full_size hg, ← Nat.mul_succ] at saved
      exact saved.trans (ih (n := n) (by omega))

private theorem initial (x : Trace h s t n) : Range h s t 0 0 n :=
  ⟨le_rfl, by decide,x,fun _ hi => by omega,fun _ _ _ _ _ _ _ _ => by omega⟩

theorem tree (q : Returned .sign h seed s t) : Range h s t 0 389340 31165283 := by
  obtain ⟨u,setup,path⟩ := q.trace
  have a := initial (ordinary (h := h) setup)
  have b := groups (n := 34) path rfl
  exact (a.trans b).cast rfl rfl (tree_prices .sign).1

/-- Starting at the actual signer tree call. The mark witnesses
refer to the same run and final state as the port and output facts. -/
theorem signer {sk : SecretKey} (pc : s.pc = 0x5808) (zero : s.getReg .x11 = 0)
    (key : readBuffer s 0 32 = sk) (h : Hash) :
    ∃ t, Runs .sign h s t 31165296 88986561 380723 ∧
      AtPorts .sign h (sk.extractLsb' 128 128) (s.getReg .x1) (s.getReg .x2) t ∧
      Range h s t 0 389340 31165296 := by
  obtain ⟨v,first,out⟩ := TopCall.signer.call pc
  obtain ⟨w,_,done⟩ := LeafAll.tree .sign out.pc ((out.regs _ (by decide)).trans zero)
    (out.seed key) h
  have ret : w.pc = 0x5808 + 0x10 := by rw [done.pc,out.ra]; rfl
  obtain ⟨u,last,p⟩ := TopCall.signer.ports ret
  have a := initial (ordinary (h := h) first)
  have b := tree done
  have c := skip (ordinary (h := h) last) b.bound (by
    intro z hz
    have far := hz.1
    apply p.frame <;> rintro rfl <;> exact absurd far (by decide))
  have full : Range h s u 0 389340 31165296 := (a.trans b).trans c
  obtain ⟨t,run,ports⟩ := LeafAll.signer pc zero key h
  have eq := full.trace.unique ⟨_,_,run⟩
  subst u
  exact ⟨t,run,ports,full⟩

theorem all_marks (q : Range h s t 0 389340 n)
    {f d k : Nat} (hf : f < 412) (hd : d < 22) (hk : k ≤ LeafMark.last d) :
    ∃ v, Visit h s t n f d k v ∧ read t (LeafMark.index f d k) = live v :=
  q.stored f d k hf hd hk (Nat.zero_le _) (index_lt hf hd hk)

end Alias29.U2752.Retained
