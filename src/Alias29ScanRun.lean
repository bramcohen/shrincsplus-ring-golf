import Alias29Trial
import Alias29Sim
namespace Alias29.Images.Hot
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Scheme
noncomputable section
open Classical
set_option maxHeartbeats 500000

def Cost (c : ExecCost) := c.steps ≤ 119*c.calls ∧ c.cycles ≤ 248*c.calls ∧ c.blocks = c.calls
theorem Cost.add {c d : ExecCost} (h : Cost c) (g : Cost d) : Cost (c.add d) := by
  unfold Cost at *
  simp only [ExecCost.add]
  omega

def next (s : MachineState) (a : BitVec 256) : MachineState :=
  if h : Ready s then (((trial s h).2.2.2.2.2 a).choose_spec.choose_spec.choose) else s

def One (s t : MachineState) (a : BitVec 256) (c : ExecCost) : Prop :=
  t = next s a ∧ done (response s a) t ∧ Cost c ∧ c.calls = 1 ∧ (t.pc = Sign.PC_hot_live ↔ A1 (response s a) = true)

theorem once (s : MachineState) (hr : Ready s) :
    SimRun Sign.image s (hQuery (hashInput (beforeHash s))) 119 (One s) := by
  obtain ⟨pre,hf,h5,hv,hb,ho⟩ := trial s hr
  have first := SimRun.steps_then pre (SimRun.of_hash hf h5 hv rfl)
  refine SimRun.then_steps_var (M := 107) first ?_
  rintro t a c ⟨d,⟨rfl,rfl⟩,_,rfl⟩ _
  have h := ho a
  let k := h.choose
  let r := h.choose_spec.choose
  let u := h.choose_spec.choose_spec.choose
  obtain ⟨hs,hk,hr',hg,haccept⟩ := h.choose_spec.choose_spec.choose_spec
  have he : u = next s a := by
    unfold next
    rw [dif_pos hr]
  refine ⟨k,r,u,hk.trans hr',hs,he,hg,?_,rfl,haccept⟩
  unfold Cost
  have hkr : k ≤ r := hk
  have hrr : r ≤ 107 := hr'
  simp only [ExecCost.add, hb, ORACLE_QUERY_RISCV_CYCLES]
  change 12 + k ≤ 119 ∧ 141 + r ≤ 248 ∧ True
  exact ⟨Nat.add_le_add_left (hkr.trans hrr) _,Nat.add_le_add_left hrr _,True.intro⟩

theorem keep {s t : MachineState} {a : BitVec 256} (h : done (response s a) t) :
    t.getReg .x19 = s.getReg .x19 ∧
    (t.pc = Sign.PC_hot_entry → Ready s → Ready t) := by
  have e : track t = track s := h.1
  simp only [track, Prod.mk.injEq] at e
  constructor
  · tauto
  · unfold Ready
    intro hp hr
    obtain ⟨_,h1,h2,h3,h4⟩ := hr
    exact ⟨hp,(show t.getReg .x1 = s.getReg .x1 by tauto).trans h1,
      (show t.getReg .x25 = s.getReg .x25 by tauto).trans h2,
      (show t.getReg .x26 = s.getReg .x26 by tauto).trans h3,
      (show t.getReg .x27 = s.getReg .x27 by tauto).trans h4⟩
def loop : Nat → MachineState → OracleComp HashSpec MachineState
  | 0,s => pure s
  | n+1,s => hQuery (hashInput (beforeHash s)) >>= fun a =>
    let t := next s a
    if t.pc = Sign.PC_hot_entry then loop n t else pure t

def Settled (n : Nat) (s t : MachineState) (c : ExecCost) :=
  track t = track s ∧ Cost c ∧ c.calls ≤ n ∧
  ((t.pc = Sign.PC_hot_live ∧ (t.getReg .x18).toNat + 1 = (s.getReg .x18).toNat + c.calls) ∨
    (t.pc = Sign.PC_hot_fail ∧ c.calls = n ∧ t.getReg .x18 = t.getReg .x19))

theorem again (n : Nat) (s : MachineState) (hr : Ready s) (pos : 0 < n)
    (endAt : (s.getReg .x18).toNat + n = (s.getReg .x19).toNat) :
    SimRun Sign.image s (loop n s) (119*n) (fun t u c => t = u ∧ Settled n s t c) := by
  induction n generalizing s with
  | zero => omega
  | succ n ih =>
    rw [loop]
    let P := fun (_ : MachineState) (_ : BitVec 256) (c : ExecCost) (t u : MachineState)
          (d : ExecCost) => t = u ∧ Settled (n+1) s t (c.add d)
    refine SimRun.conseq (SimRun.bind (m₂ := 119*n) (P₂ := P) (once s hr) ?_) (by omega) ?_
    · rintro t a c ⟨he,hd,hc,h1,haccept⟩ _
      have htrack : track t = track s := hd.1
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
        refine ⟨hu,htr.trans htrack,hc.add hd',?_,?_⟩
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
        change _ ∧ Settled _ _ _ (c.add ExecCost.zero)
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
        change _ ∧ Settled _ _ _ (c.add ExecCost.zero)
        rw [ExecCost.add_zero]
        rw [hj] at hl
        exact ⟨rfl,htrack,hc,by omega,Or.inr ⟨hp,by omega,eq⟩⟩
    · rintro t u c ⟨_,_,_,_,_,_,hg,_,rfl⟩ _
      exact hg
#print axioms once
#print axioms again
end
end Alias29.Images.Hot
