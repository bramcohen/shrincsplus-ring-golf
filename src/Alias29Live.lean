import Alias29HotRun
import Alias29CallVerify
namespace Alias29.Images.Hot
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Scheme
noncomputable section
open Classical
set_option maxHeartbeats 500000

def Low (s t : MachineState) := ∀ a : Word, a.toNat < 4096 → t.getMem a = s.getMem a
theorem responseLow (s : MachineState) (a : BitVec 256) : Low s (response s a) := by
  intro x hx
  have ne (b : Word) (hb : 4096 ≤ b.toNat) : x ≠ b := by intro h; rw [h] at hx; omega
  have h1 := ne 4104#64 (by decide)
  have h2 := ne 4112#64 (by decide)
  have h3 := ne 4160#64 (by decide)
  have h4 := ne 4168#64 (by decide)
  have h5 := ne 4176#64 (by decide)
  have h6 := ne 4184#64 (by decide)
  change (if x == 4184#64 then a.extractLsb' 192 64 else
          if x == 4176#64 then a.extractLsb' 128 64 else
          if x == 4168#64 then a.extractLsb' 64 64 else
          if x == 4160#64 then a.extractLsb' 0 64 else (beforeHash s).getMem x) = _
  simp only [beq_iff_eq, h3,h4,h5,h6, if_false]
  unfold beforeHash
  apply Result.toState_getMem_frame
  intro p hp
  change p ∈ [_,_] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl
  · exact h2
  · exact h1

def Live (s t : MachineState) :=
  Frame s t ∧ Low s t ∧ (t.pc = Sign.PC_hot_live → picks s (raw t) = true)
theorem Live.trans {s t u : MachineState} (g : Live t u) (h : Live s t) (hr : Ready s) :
    Live s u := by
  refine ⟨⟨g.1.1.trans h.1.1,fun a ha => (g.1.2 a ha).trans (h.1.2 a ha)⟩,fun a ha => (g.2.1 a ha).trans (h.2.1 a ha),?_⟩
  intro hp
  have ht : picks t (raw u) = picks s (raw u) :=
    Frame.gate h.1 hr.2.1 hr.2.2.2.1 _ _ _ _
  exact ht.symm.trans (g.2.2 hp)

theorem oneLive {s t : MachineState} {a : BitVec 256}
    (hr : Ready s) (he : t = next s a) (hd : done (response s a) t) : Live s t := by
  have hm : t.mem = (response s a).mem := hd.2.1
  refine ⟨⟨hd.1,?_⟩,?_,?_⟩
  · intro x hx
    change t.mem x = _
    rw [hm]
    exact (responseFrame s a).2 x hx
  · intro x hx
    change t.mem x = _
    rw [hm]
    exact responseLow s a x hx
  · intro hp
    have eq : raw t = a := by
      unfold raw MachineState.getMem
      rw [hm]
      exact raw_response s a
    rw [eq]
    exact (live_iff s hr a).mp (he ▸ hp)

def Final (n : Nat) (s t : MachineState) (c : ExecCost) :=
  Live s t ∧ Cost c ∧ c.calls ≤ n ∧
  ((t.pc = Sign.PC_hot_live ∧ (t.getReg .x18).toNat + 1 = (s.getReg .x18).toNat + c.calls) ∨
    (t.pc = Sign.PC_hot_fail ∧ c.calls = n ∧ t.getReg .x18 = t.getReg .x19))

theorem againLive (n : Nat) (s : MachineState) (hr : Ready s) (pos : 0 < n)
    (endAt : (s.getReg .x18).toNat + n = (s.getReg .x19).toNat) :
    SimRun Sign.image s (loop n s) (119*n) (fun t u c => t = u ∧ Final n s t c) := by
  induction n generalizing s with
  | zero => omega
  | succ n ih =>
    rw [loop]
    let P := fun (_ : MachineState) (_ : BitVec 256) (c : ExecCost) (t u : MachineState)
          (d : ExecCost) => t = u ∧ Final (n+1) s t (c.add d)
    refine SimRun.conseq (SimRun.bind (m₂ := 119*n) (P₂ := P) (once s hr) ?_) (by omega) ?_
    · rintro t a c ⟨he,hd,hc,h1,haccept⟩ _
      have htrack := oneLive hr he hd
      obtain ⟨hj,hread⟩ := keep hd
      have inc : (s.getReg .x18 + 1).toNat = (s.getReg .x18).toNat + 1 := by
        rw [BitVec.toNat_add]
        have hs := (s.getReg .x19).isLt
        change ((s.getReg .x18).toNat + 1) % 2^64 = _
        exact Nat.mod_eq_of_lt (by omega)
      change SimRun Sign.image t (if (next s a).pc = Sign.PC_hot_entry then loop n (next s a) else pure (next s a)) _ _
      rw [← he]
      rcases hd.2.2 with ⟨hp,hi,hl⟩|⟨hp,hi⟩|⟨hp,hi,hl⟩
      · rw [if_pos hp]
        change t.getReg .x18 = s.getReg .x18 + 1 at hi
        have ht : (t.getReg .x18).toNat = (s.getReg .x18).toNat + 1 := by rw [hi,inc]
        rw [BitVec.lt_def] at hl
        rw [hj] at hl
        have e : (t.getReg .x18).toNat + n = (t.getReg .x19).toNat := by rw [hj]; omega
        refine (ih t (hread hp hr) (by omega) e).conseq le_rfl ?_
        rintro u v d ⟨hu,htr,hd',hb,hend⟩ _
        refine ⟨hu,htr.trans htrack hr,hc.add hd',?_,?_⟩
        · change c.calls+d.calls ≤ _; omega
        · simp only [ExecCost.add]
          rcases hend with ⟨hp',hi'⟩|⟨hp',hc',hi'⟩
          · exact Or.inl ⟨hp',by omega⟩
          · exact Or.inr ⟨hp',by omega,hi'⟩
      · rw [if_neg (by rw [hp];decide)]
        change t.getReg .x18 = s.getReg .x18 at hi
        refine (SimRun.of_steps_val t (Steps.refl (image:=Sign.image) t)).conseq (Nat.zero_le _) ?_
        rintro _ _ _ ⟨rfl,rfl,rfl⟩ _
        unfold P
        change _ ∧ Final _ _ _ (c.add ExecCost.zero)
        rw [ExecCost.add_zero]
        exact ⟨rfl,htrack,hc,by omega,Or.inl ⟨hp,by rw [hi,h1]⟩⟩
      · rw [if_neg (by rw [hp];decide)]
        change t.getReg .x18 = s.getReg .x18 + 1 at hi
        have ht : (t.getReg .x18).toNat = (s.getReg .x18).toNat + 1 := by rw [hi,inc]
        rw [BitVec.le_def] at hl
        have eq : t.getReg .x18 = t.getReg .x19 := by
          apply BitVec.eq_of_toNat_eq
          rw [hj] at hl ⊢;omega
        refine (SimRun.of_steps_val t (Steps.refl (image:=Sign.image) t)).conseq (Nat.zero_le _) ?_
        rintro _ _ _ ⟨rfl,rfl,rfl⟩ _
        unfold P
        change _ ∧ Final _ _ _ (c.add ExecCost.zero)
        rw [ExecCost.add_zero]
        rw [hj] at hl
        exact ⟨rfl,htrack,hc,by omega,Or.inr ⟨hp,by omega,eq⟩⟩
    · rintro t u c ⟨_,_,_,_,_,_,hg,_,rfl⟩ _
      exact hg
theorem scannerLive (n : Nat) (s : MachineState) (hr : Ready s) (hh : Header s) (pos : 0 < n)
    (he : (s.getReg .x18).toNat+n = (s.getReg .x19).toNat) :
    SimRun Sign.image s (scan (message s) (picks s) n (s.getReg .x18)) (119*n)
      (fun t o c => Final n s t c ∧ o = observe t) := by
  rw [←same n s hr hh he]
  refine (SimRun.map observe (againLive n s hr pos he)).conseq le_rfl ?_
  rintro _ _ _ ⟨_,⟨rfl,h⟩,rfl⟩ _
  exact ⟨h,rfl⟩
theorem selectedLive (n : Nat) (s : MachineState) (f : Filter)
    (hr : Ready s) (hh : Header s) (hc : Consts s) (ht : Table s) (hm : Matches s f)
    (pos : 0 < n) (he : (s.getReg .x18).toNat+n = (s.getReg .x19).toNat) :
    ShrincsGolfCandidate.S2795.Machine.Base.SimRun Sign.image s
      (scan (message s) (fun a => f.pick (answer a)) n (s.getReg .x18)) (119*n)
      (fun t o c => Final n s t c ∧ o = observe t) := by
  have h := scannerLive n s hr hh pos he
  rw [show picks s = (fun a => f.pick (answer a)) from funext (select hr hc ht hm)] at h
  exact h
#print axioms selectedLive
end
end Alias29.Images.Hot
