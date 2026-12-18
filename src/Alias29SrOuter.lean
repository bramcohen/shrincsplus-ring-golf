import Alias29SrResult
namespace Alias29.Images.Tree
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Dp FieldTree FieldTree.Sr
set_option maxRecDepth 4900
set_option maxHeartbeats 250000
noncomputable section

variable {u v : MachineState} {m : Mode} {xs : List Value}

def Safe (u v : MachineState) := MemEqOutside
  [(0x1000,0x1060),(327744,340864),(0x110000,0xdd3000),stk u 144] u v

theorem safePlaces (h : Safe u v) (sp : u.getReg .x2 = BitVec.ofNat 64 m.frame) (a : Word)
    (ha : fixedRange m a ∨ (340864 ≤ a.toNat ∧ a.toNat < 393216) ∨
        (0xde0000 ≤ a.toNat ∧ a.toNat < 0xfcfb00)) :
    v.getMem a = u.getMem a := by
  have b : 0xfcfb00+144 ≤ (u.getReg .x2).toNat ∧ (u.getReg .x2).toNat = m.frame := by
    rw [sp];cases m <;> decide
  apply h
  unfold fixedRange at ha
  simp only [List.mem_cons,List.not_mem_nil,or_false,or_imp,forall_and,forall_eq,stk]
  omega

theorem Safe.leaves (h : Safe u v) (sp : u.getReg .x2 = BitVec.ofNat 64 m.frame) (len : xs.length = 412)
    (old : Leaves u xs) : Leaves v xs := by
  intro i hi
  have r : 340864 ≤ address i ∧ address i < 393196 := by
    obtain ⟨l,r⟩ := range (i:=i) (by omega)
    unfold address;omega
  have keep (k : Word) (hk : k.toNat ≤ 16) :
      v.getMem (BitVec.ofNat 64 (address i)+k) = u.getMem (BitVec.ofNat 64 (address i)+k) := by
    refine safePlaces h sp _ (.inr (.inl ?_))
    rw [BitVec.toNat_add,BitVec.toNat_ofNat];omega
  exact ⟨by simpa only [BitVec.add_zero] using (keep 0#64 (by decide)).trans (by simpa only [BitVec.add_zero] using (old i hi).1 : u.getMem (BitVec.ofNat 64 (address i)+0#64) = _),
     (keep 8#64 (by decide)).trans (old i hi).2.1,(keep 16#64 (by decide)).trans (old i hi).2.2⟩

theorem hard3 : (htShape 3).hard = 101364 := by decide +kernel

theorem concreteSearch (sk : SecretKey) (step : Picked → BitVec 256 → Loop.Body)
    (msrun : MsSpec3 m.image m.ms_search) : Search (plan sk step) Picked.At m searchTop where
  same _ _ _ h := h.same
  call := by
    intro u ys h sp a len legal leaves
    have run := msrun u (htCtx 3 0 (ys.map toNode)) (htShape 3) 9 3 0 (BitVec.ofNat 64 m.profilePtr) 327680 h.pc
      (.ht 3 0 _ (by decide) (by decide)) rfl (topPage a)
      (by cases m <;> decide) (by rw [sp]; cases m <;> decide) (by cases m <;> decide)
      (by decide) (by decide) (by decide) (pairInputs leaves legal len)
      (by unfold StackMS;rw [sp];cases m <;> decide) h.profile h.heap h.index
    refine (SimRun.map (Option.map (Picked.mk ys)) run).conseq (by rw [hard3];decide) ?_
    rintro v _ c ⟨o,⟨r,cost,got⟩,rfl⟩ _
    have safe : Safe u v := r.2.2
    have pc : v.pc = pos m 74 := by rw [r.1,h.ret];cases m <;> decide
    have cash : Cash c 101364 66095278 := by
      rw [hard3] at cost
      exact ⟨cost.2.1,cost.2.2.le,cost.1⟩
    refine ⟨pc,(r.2.1 .x2 (by decide)).trans sp,fun x e => safePlaces safe sp x (.inl e),?_,?_,cash⟩
    · cases o with
      | none => exact got
      | some p =>
        have g : v.getReg .x10 = 1#64 ∧ PairAt v 327680 (htShape 3) p := got
        exact ⟨g.1,bothPicked g.2⟩
    · intro p e
      cases o with
      | none => contradiction
      | some q =>
        have g : v.getReg .x10 = 1#64 ∧ PairAt v 327680 (htShape 3) q := got
        have eq : Picked.mk ys q = p := Option.some.inj e
        subst p
        exact ⟨len,legal,safe.leaves sp len leaves,g.2⟩

#print axioms concreteSearch
end
end Alias29.Images.Tree
