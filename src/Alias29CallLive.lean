import Alias29CallSign
namespace Alias29.Images.Caller
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Hot Digest
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795
set_option maxHeartbeats 75000
set_option maxRecDepth 3500
noncomputable section

theorem rawWords (s : MachineState) : Check.Words s (raw s) := by
  unfold Check.Words raw
  refine ⟨?_,?_,?_,?_⟩
  · rw [BitVec.extractLsb'_append_eq_of_add_le (by decide),BitVec.extractLsb'_eq_self]
  · rw [BitVec.extractLsb'_append_eq_of_le (by decide),
        BitVec.extractLsb'_append_eq_of_add_le (by decide),BitVec.extractLsb'_eq_self]
  · rw [BitVec.extractLsb'_append_eq_of_le (by decide),BitVec.extractLsb'_append_eq_of_le (by decide),
        BitVec.extractLsb'_append_eq_of_add_le (by decide),BitVec.extractLsb'_eq_self]
  · rw [BitVec.extractLsb'_append_eq_of_le (by decide),BitVec.extractLsb'_append_eq_of_le (by decide),
        BitVec.extractLsb'_append_eq_of_le (by decide),BitVec.extractLsb'_eq_self]

theorem preload_low (s : MachineState) (a : Word) (h : a.toNat < 4096) :
    (boot.res.toState s).getMem a = s.getMem a := by
  apply Result.toState_getMem_frame
  intro p hp
  change p ∈ [_,_,_,_,_,_] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> intro e <;> rw [e] at h <;>
    revert h <;> simp only [Addr.eval] <;> decide

def Same (s u : MachineState) :=
  High s u 4192 ∧ Low s u ∧ stable u = stable s ∧ u.getReg .x8 = s.getReg .x8 ∧ u.getReg .x9 = s.getReg .x9 ∧
    u.getReg .x21 = s.getReg .x21

theorem before {s t : MachineState} (g : Frame (boot.res.toState s) t) (l : Low (boot.res.toState s) t) : Same s t := by
  refine ⟨fun a ha => (g.2 a ha).trans (preload_mem s a ha),fun a ha => (l a ha).trans (preload_low s a ha),?_,?_⟩
  · have h := g.1
    change stable t = stable (boot.res.toState s)
    simp only [stable,track,Prod.mk.injEq] at h ⊢
    tauto
  have h := g.1
  simp only [track,Prod.mk.injEq] at h
  change t.getReg .x8 = (boot.res.toState s).getReg .x8 ∧
    t.getReg .x9 = (boot.res.toState s).getReg .x9 ∧ t.getReg .x21 = (boot.res.toState s).getReg .x21
  tauto

def Exit (s : MachineState) (n : Nat) (f : Filter) (t : MachineState) (o : Decision) (c : ExecCost) :=
  c.calls ≤ n ∧ c.blocks = c.calls ∧ c.steps ≤ 570 + 119*c.calls ∧ c.cycles ≤ 570 + 248*c.calls ∧
  ∃ u, Same s u ∧
    ((∃ h : good (limbs (answer (raw u))), o = some (u.getReg .x18,raw u) ∧
      f.pick (answer (raw u)) = true ∧
      (u.getReg .x18).toNat+1 = (s.getReg .x18).toNat+c.calls ∧ Signed u t ⟨answer (raw u),h⟩) ∨
    (o = none ∧ c.calls = n ∧ Reject Sign.image u t))

theorem rawGood (f : Filter) (a : BitVec 256) (h : f.pick (answer a) = true) :
    good (limbs (answer a)) := by
  by_contra hg
  rw [Filter.pick,dif_neg hg] at h
  contradiction

theorem full (n : Nat) (s : MachineState) (f : Filter) (hp : s.pc = initPC)
    (ht : Table s) (hc : At s 16775792 ro) (hm : Matches s f) (pos : 0 < n)
    (he : (s.getReg .x18).toNat+n = (s.getReg .x19).toNat)
    (ha : At s 16760832 alphabet) (h21 : s.getReg .x21 = 4992#64) :
    SimRun Sign.image s
      (scan (stream s) (fun a => f.pick (answer a)) n (s.getReg .x18))
      (29+119*n+541) (Exit s n f) := by
  obtain ⟨pre,ready⟩ := setup s hp
  have hconst := preload_constants hc
  have htab := preload_table ht
  have hmatch := preload_filter hm
  have run := selectedLive n _ f ready (setup_header s) hconst htab hmatch pos he
  rw [preload_stream] at run
  refine SimRun.then_steps_var (M := 541) (SimRun.steps_then pre run) ?_
  rintro u o c ⟨d,⟨⟨hl,⟨hs,hc',hb⟩,hn,ed⟩,rfl⟩,_,rfl⟩ _
  have eq := before hl.1 hl.2.1
  rcases ed with ⟨live,idx⟩|⟨fail,fc,_⟩
  · have pick := hl.2.2 live
    rw [select ready hconst htab hmatch] at pick
    have hg := rawGood f _ pick
    obtain ⟨k,p,t,g,hk,hp',done⟩ := sign hg live (rawWords u) (eq.2.2.2.2.2.trans h21)
      (eq.1.alpha ha (by decide)) (eq.1.ro hc (by decide))
    refine ⟨k,p,t,hk.trans hp',g,?_⟩
    unfold Exit
    simp only [ExecCost.add,Nat.zero_add,Nat.add_zero]
    refine ⟨hn,hb,by omega,by omega,u,eq,Or.inl ⟨hg,?_,pick,idx,done⟩⟩
    rw [observe,if_pos live]
  · have h11 := run11 u fail True.intro
    have h10 := run10 (st11 u) rfl True.intro
    refine ⟨_,_,_,by decide,h11.trans h10,?_⟩
    unfold Exit
    simp only [ExecCost.add,Nat.zero_add,Nat.add_zero]
    refine ⟨hn,hb,by omega,by omega,u,eq,Or.inr ⟨?_,fc,call10 _,rfl,rfl,rfl⟩⟩
    rw [observe,if_neg (by rw [fail];decide)]
#print axioms full
end
end Alias29.Images.Caller
