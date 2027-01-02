import LeafRetainedChain

/-! Retention across the leaf exporter, the next leaf's setup,
coefficient conversion and the PRF answer array. -/

namespace Alias29.U2752.Retained
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark LeafAll
set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 1350000

variable {s u t : MachineState} {g j : Nat} {h : Hash} {seed : BitVec 128}

private theorem export_frame {f : Nat} (q : Exported s t f) (hf : f < 412) (p : Word)
    (hp : Bank p) : t.getMem p = s.getMem p := by
  have far := hp.1
  apply q.frame
  intro i hi
  apply ne_of_apply_ne BitVec.toNat
  rw [BitVec.toNat_add, triples_nat hf, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show 8*i < 2^64 by omega),Nat.mod_eq_of_lt (by omega)]
  omega

/-- Every slot belonging to this leaf survives the exporter. The final
state is the same one as in the complete leaf execution theorem. -/
theorem leaf (e : Entry .sign s g j) (hj : j < LeafMark.size g) (h : Hash) :
    ∃ t, Range h s t (945*(12*g+j)) (945*(12*g+j+1)) (leafSteps .sign g j) ∧
      Outcome .sign h s t g j := by
  have hf : 12*g+j < 412 := by unfold LeafMark.size at hj; omega
  obtain ⟨u, setup, pc, digit, ends, ptr, regs, mem⟩ := leaf_start .sign e.pc e.leaf
  have first : AtChain .sign u (12*g+j) (digits g) 0 :=
    ⟨pc, ⟨(regs _ (by decide)).trans e.ports.mode,(regs _ (by decide)).trans e.ports.input,
      (regs _ (by decide)).trans e.ports.len,(regs _ (by decide)).trans e.ports.output,
      (regs _ (by decide)).trans e.ports.radix⟩,(regs _ (by decide)).trans e.top,ends,digit,ptr⟩
  obtain ⟨v,_,path,exit⟩ := all_chains first hf (digit_range g).1 (digit_range g).2 h
  have kept : RegsPreserved (.x28 :: loopRegs) s v :=
    regs.trans path.regs (by decide) (by decide)
  obtain ⟨w, finish, out⟩ := dispatch (m := .sign) exit.pc exit.ends hj
    ((kept _ (by decide)).trans e.dst) ((kept _ (by decide)).trans e.leaf)
    ((kept _ (by decide)).trans e.count) ((kept _ (by decide)).trans e.offset)
  have body := chains (n := 22) path hf rfl
  have a := skip (h := h) (ordinary setup) (body.ordered.trans body.bound) (fun p _ => mem p)
  have b := skip (h := h) (ordinary finish) body.bound (export_frame out.output hf)
  have saved : Range h s w (945*(12*g+j)) (945*(12*g+j+1)) (leafSteps .sign g j) := by
    refine ((a.trans body).trans b).cast rfl rfl ?_
    rw [leafSteps, chainSteps, (chain_prices .sign).1]
  obtain ⟨t,r,result⟩ := LeafAll.run e hj h
  have eq := saved.trace.unique ⟨_,_,r⟩
  subst w
  exact ⟨_,saved,result⟩

theorem leaves (n : Nat) (cur : Entry .sign s g j) (stop : j+(n+1) = LeafMark.size g) (h : Hash) :
    ∃ t, Range h s t (945*(12*g+j)) (945*(12*g+LeafMark.size g))
      (ordinarySteps .sign g * (n+1) + LeafAll.extra g) := by
  induction n generalizing s j with
  | zero =>
    obtain ⟨t,one,_⟩ := leaf cur (by omega) h
    have tailCost : exitCost g j = 22 + LeafAll.extra g := by
      rw [exitCost, if_neg (show ¬j+1 < LeafMark.size g by omega), LeafAll.extra]
      split <;> rfl
    refine ⟨t,one.cast rfl (by omega) ?_⟩
    rw [leafSteps, tailCost, ordinarySteps, Nat.mul_one]
    exact (Nat.add_assoc _ _ _).symm
  | succ n ih =>
    have more : j+1 < LeafMark.size g := by omega
    obtain ⟨u,first,q⟩ := leaf cur (by omega) h
    obtain ⟨t,rest⟩ := ih (q.next_leaf more) (by omega)
    have a : leafSteps .sign g j = ordinarySteps .sign g := by
      rw [leafSteps, exitCost, if_pos more]
      rfl
    refine ⟨_,(first.trans rest).cast rfl rfl ?_⟩
    rw [a,Nat.mul_succ _ (n+1)]
    omega

theorem part (q : LeafAll.Part .sign h seed g s u t) :
    Range h s t (945*(12*g)) (945*(12*g+LeafMark.size g)) (partSteps .sign g) := by
  have entry := CoeffEntry.of_prf q.entry
  obtain ⟨v,setup,ready⟩ := convert entry
  have hg := q.bound
  have pos : 0 < LeafMark.size g := by unfold LeafMark.size; omega
  obtain ⟨w,rest⟩ := leaves (LeafMark.size g - 1) ready.first (by omega) h
  rw [Nat.sub_add_cancel pos] at rest
  have su : Trace h s u (TreeLeaf.groupCost g).steps := ⟨_,_,q.prf⟩
  have bound : 945*(12*g) ≤ 389340 := by omega
  have a := skip su bound (by
    intro p hp
    have far := hp.1
    have size : TreeLeaf.calls g ≤ 13 := by unfold TreeLeaf.calls TreeLeaf.size; omega
    exact q.kept.frame p (by omega) (by omega))
  have b := skip (h := h) (ordinary setup) bound (by
    intro p hp
    have far := hp.1
    apply ready.frame
    unfold LeafPoly.OutsideCoeffs LeafPoly.OutsideAnswers
    exact ⟨by omega,by omega⟩)
  have all : Range h s w _ _ (partSteps .sign g) := a.trans (b.trans rest)
  have eq := all.trace.unique ⟨_,_,q.trace⟩
  subst w
  exact all

end Alias29.U2752.Retained
