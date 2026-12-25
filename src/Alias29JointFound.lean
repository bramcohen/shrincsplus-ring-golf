import Alias29JointRestore
/- Adapted from 2756 Match search routines and S2795 word helpers. -/
set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
namespace Alias29.Images.FieldTree.Sr
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Dp Startup
open ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme
open Pre (htCarryT)
namespace Path
open Alias29.Images.Ring (code)

theorem sameNode {s t : MachineState} (hm : ∀ a,t.getMem a=s.getMem a) {a : Word} {x : Node}
    (h : NodeAt s a x) : NodeAt t a x :=
  ⟨(hm _).trans h.1,(hm _).trans h.2.1,(hm _).trans h.2.2⟩
theorem sameVT {s t : MachineState} (hm : ∀ a,t.getMem a=s.getMem a) {a : Word} {v : VT} {i : Nat}
    (h : VTAt s a v i) : VTAt t a v i := by
  induction v generalizing i with
  | low x n => exact ⟨sameNode hm h.1,(hm _).trans h.2⟩
  | up x l r il ir => exact ⟨sameNode hm h.1,il h.2.1,ir h.2.2⟩
/-- From the return of `ms_search` with a tree to `restore_s8`: nonce, path and the two top nodes. -/
theorem runFound (s : MachineState) (hpc : s.pc = 0x3258#64) {hp j n q : Nat} {t : Tr} {p : VT × VT} (hn : n < 6) (hf : full t (n + 1) = true) (hj : j / 2 ^ (n + 1) = 1)
    (h8 : hp % 8 = 0) (h5 : 0x5000 ≤ hp) (hh : hp + 0x1000 ≤ MS_STATE) (h : PairAt s (BitVec.ofNat 64 hp) t p)
    (h2 : s.getReg .x2 = BitVec.ofNat 64 q) (h18 : s.getReg .x18 = BitVec.ofNat 64 j) (h23 : s.getReg .x23 = BitVec.ofNat 64 hp) :
    ∃ v, Steps Sign.image s (7 + 12 * (n + 1) + 9) (7 + 12 * (n + 1) + 9) v ∧ v.pc = 0x33c4#64 ∧ v.getReg .x5 = BitVec.ofNat 64 (q + 80) ∧ v.getReg .x16 = 1#64 ∧
      NodeRegs v .x10 .x11 .x12 p.1.val ∧ NodeRegs v .x13 .x14 .x15 p.2.val ∧ RegsPreserved (.x18 :: callerClob) s v ∧
      MemEqOutside [(0x1a40, 0x1a48), (mnodeA 0, mnodeA (n + 1))] s v ∧ NonceAt v 4 (openPair p (route (n + 1) j)).2 ∧
      ∀ k < n + 1, NodeAt v (BitVec.ofNat 64 (mnodeA k)) ((openPair p (route (n + 1) j)).1.getD k 0) := by
  have ho := opens_pair hf h hj
  have hj2 : j < 128 := by
    have h := Nat.lt_mul_div_succ j (Nat.two_pow_pos (n + 1))
    rw [hj] at h
    have := Nat.pow_le_pow_right (n := 2) (by decide) (show n + 1 ≤ 6 by omega)
    omega
  have hh' : hp + 0x1000 ≤ 0x110000 := hh
  have ea : s.getReg .x23 + s.getReg .x18 <<< 5 + 24#64 = BitVec.ofNat 64 (hp + 32 * j + 24) := by
    rw [h23, h18, bv_shl_ofNat_eq j 5 (by decide) (by omega), bv_ofNat_add, bv_ofNat_add _ 24]; congr 1; omega
  have o1 : bN.res.obligs s := by
    simp only [Result.obligs, bN.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
    change accessValid (s.getReg .x23 + s.getReg .x18 <<< 5 + 24#64) 8 = true
    rw [ea]; refine valid8 ?_ ?_ <;> (try unfold MEMORY_BYTES) <;> omega
  have s1 := symRun_sound bN (bsAt 242 7 (by decide)) s hpc o1
  have r1 : RegsPreserved [.x5, .x6, .x30] s (bN.res.toState s) := SymState.regsPreserved rfl s _
  have m1 : ∀ b, (bN.res.toState s).getMem b = if b = 0x1a40#64 then s.getMem (s.getReg .x23 + s.getReg .x18 <<< 5 + 24#64) else s.getMem b := fun b => rfl
  have p1 : (bN.res.toState s).pc = 0x3274#64 := rfl
  have a30 : (bN.res.toState s).getReg .x30 = BitVec.ofNat 64 (mnodeA 0) := rfl
  generalize bN.res.toState s = u at *
  have f1 : MemEqOutside [(0x1a40, 0x1a48)] s u := fun b hb => by
    rw [m1, if_neg]
    rintro rfl
    have := hb _ List.mem_cons_self
    simp at this
  have nc : u.getMem 0x1a40#64 = BitVec.ofNat 64 (openPair p (route (n + 1) j)).2 := by
    rw [m1, if_pos rfl, ea, ← ho.1, bv_ofNat_add, Nat.add_assoc]
  have far : ∀ m w, m + w < 0x1a40 ∨ 0x1a48 ≤ m → ∀ x ∈ [((0x1a40 : Nat), (0x1a48 : Nat))], m + w < x.1 ∨ x.2 ≤ m := fun m w h => by simpa using h
  have kp : ∀ {k : Nat} {z : Node}, k < 128 → NodeAt s (BitVec.ofNat 64 hp + BitVec.ofNat 64 (32 * k)) z → NodeAt u (BitVec.ofNat 64 hp + BitVec.ofNat 64 (32 * k)) z := fun hk h => by
    rw [bv_ofNat_add] at h ⊢
    exact node_frame f1 (by omega) (far _ _ (by omega)) h
  obtain ⟨v, s2, p2, r2, m2, n2⟩ := pathLoop hj (by omega) h8 hh h5 (fun k => (openPair p (route (n + 1) j)).1.getD k 0) (fun k hk => (ho.2.2 k hk).2) n 0 u (by omega) p1
    (by rw [pow_zero, Nat.div_one]; exact (r1 _ (by decide)).trans h18) ((r1 _ (by decide)).trans h23) a30
    fun i hi => kp (idx_arith _ ((Nat.div_le_self _ _).trans_lt hj2)).2.2.2 (ho.2.2 i hi).1
  have v23 : v.getReg .x23 = BitVec.ofNat 64 hp := (r2 _ (by decide)).trans ((r1 _ (by decide)).trans h23)
  have v2 : v.getReg .x2 = BitVec.ofNat 64 q := (r2 _ (by decide)).trans ((r1 _ (by decide)).trans h2)
  have top : ∀ k z, k < 128 → NodeAt s (BitVec.ofNat 64 hp + BitVec.ofNat 64 (32 * k)) z → NodeAt v (BitVec.ofNat 64 (hp + 32 * k)) z := fun k z hk h => by
    have := kp hk h
    rw [bv_ofNat_add] at this
    exact node_frame m2 (by omega) (by simp only [List.forall_mem_singleton]; unfold mnodeA; omega) this
  have t1 := top 2 _ (by decide) (vt_node h.left)
  have t2 := top 3 _ (by decide) (vt_node h.right)
  have i1 : InMerkle p.1.val ∧ InMerkle p.2.val := by
    have := h.fit
    cases t with
    | tip _ => exact this.elim
    | join _ _ _ _ => exact ⟨fit_val this.1, fit_val this.2⟩
  have o3 : bE.res.obligs v := by
    simp only [Result.obligs, bE.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
    have w : ∀ j, j % 8 = 0 → j ≤ 104 → accessValid (v.getReg .x23 + BitVec.ofNat 64 j) 8 = true := fun j a b => by
      rw [v23, bv_ofNat_add]; refine valid8 ?_ ?_ <;> (try unfold MEMORY_BYTES) <;> omega
    exact ⟨w 104 rfl (by decide), w 96 rfl (by decide), w 72 rfl (by decide), w 64 rfl (by decide)⟩
  have e : ∀ j, v.getMem (v.getReg .x23 + BitVec.ofNat 64 j) = v.getMem (BitVec.ofNat 64 (hp + j)) := fun j => by rw [v23, bv_ofNat_add]
  have b1 := t1.2.1
  have b2 := t2.2.1
  rw [bv_ofNat_add _ 8] at b1 b2
  refine ⟨_, (s1.trans s2).trans (symRun_sound bE (bsAt 261 9 (by decide)) v p2 o3), rfl, (congrArg (· + 80#64) v2).trans (bv_ofNat_add q 80), rfl,
    ⟨(e 64).trans t1.1, (e 72).trans b1, ?_⟩, ⟨(e 96).trans t2.1, (e 104).trans b2, ?_⟩, ?_, ?_, ?_, fun k hk => sameNode (fun _ => rfl) (n2 k (Nat.zero_le _) hk)⟩
  · rw [hiBit_zero i1.1]; rfl
  · rw [hiBit_zero i1.2]; rfl
  · exact (r1.trans r2 (c := .x18 :: callerClob) (by decide) (by decide)).trans (SymState.regsPreserved rfl v _ : RegsPreserved callerClob v _) (fun _ h => h) (by decide)
  · intro b hb
    simp only [List.forall_mem_cons] at hb
    exact (m2 b (by simpa using hb.2.1)).trans (f1 b (by simpa using hb.1))
  · exact (getMem_frame (n := 0x1a40) m2 (by decide) (by simp only [List.forall_mem_singleton]; unfold mnodeA; omega)).trans nc


end Path

end Alias29.Images.FieldTree.Sr
#print axioms Alias29.Images.FieldTree.Sr.Path.runFound

