import Alias29TreeSparseCycle
/- Adapted from 2756 Match/Machine/TreeLeafField and S2795/Machine helpers. -/
namespace Alias29.Images.FieldTree
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Startup Dp
set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
open ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme
open Pk (hashBufRange writeHash_getMem_ne writeHash_getMem_words writeHash_regsPreserved)
open Alias29.Images.Tree (htN below_sp coefBufA coefBufB)
open Alias29.Images.Tree (shl_ofNat)
namespace SparsePad
open FtsOwn
open SparseAt (addr)
variable {s u v : MachineState} {lf i F k : Nat}
variable {es : List Node} {x : Node}

theorem enter (h : Context F lf i) (hp : s.pc = Sign.PC_CODE_SG_ht_leaf + 0x114#64)
    (sp : s.getReg .x2 = W F) (h8 : s.getReg .x8 = 3#64) (h18 : s.getReg .x18 = W lf)
    (h27 : s.getReg .x27 = W i) (h13 : s.getReg .x13 = headWord lf i)
    (nd : NodeRegs s .x10 .x11 .x12 x) (pre : FoldPre s 3 0 i es) :
    ∃ t, Steps Sign.image s 14 20 t ∧ Ready F lf i s es 0 0 [] t x := by
  obtain ⟨v,a,p,ra,f⟩ := entryRun hp h8
  obtain ⟨w,b,q,b1,b2,b3,g⟩ := pushRun p h.hi h.align ((f.1 _ (by decide)).trans sp)
  have sw : Fr [.x1,.x5] [(F+104,F+128)] s w :=
    (f.weaken (fun _ x => x) (by simp [FtsOwn.Sub])).trans (g.weaken (by simp) (FtsOwn.Sub.refl _))
  obtain ⟨t,c,r,pos,j,l⟩ := startRun h.leaf h.ch q ((sw.1 _ (by decide)).trans h18) ((sw.1 _ (by decide)).trans h27)
  have st : Fr [.x1,.x5,.x6,.x19,.x25] [(F+104,F+128)] s t :=
    (sw.weaken (by decide) (FtsOwn.Sub.refl _)).trans (l.weaken (by decide) (by simp [FtsOwn.Sub]))
  refine ⟨t,(a.trans b).trans c,r,(st.1 _ (by decide)).trans sp,?_,?_,?_,pos,j,
    ⟨(st.1 _ (by decide)).trans nd.1,(st.1 _ (by decide)).trans nd.2.1,(st.1 _ (by decide)).trans nd.2.2⟩,
    pre.keep (by decide) (st.1 _ (by decide)) st.2 (by have := h.lo; simp; omega),
    fun k => absurd rfl k,st.weaken (by decide) ?_,rfl,fun _ hn => absurd hn (by omega)⟩
  · rw [l.2 _ (by simp),b1,ra]
  · rw [l.2 _ (by simp),b2,f.1 _ (by decide),h13]
  · rw [l.2 _ (by simp),b3,f.1 _ (by decide)]
  · intro a ha
    obtain rfl := List.mem_singleton.mp ha
    exact ⟨_,List.mem_cons_of_mem _ List.mem_cons_self,le_rfl,le_rfl⟩

structure Done (F lf i : Nat) (s : MachineState) (es : List Node) (t : MachineState) (y : Node × List Node) : Prop where
  hp : t.pc = Sign.PC_CODE_SG_ht_leaf + 0x118#64
  nd : NodeRegs t .x10 .x11 .x12 y.1
  fr : Fr callerClob (changes F lf i) s t
  slots : ∀ k < 7, Nd t (addr lf i k) (y.2.getD k 0)
  pair : foldA 3 ≤ i → PairBlk t 3 0 es

theorem finish {xs : List Node} (h : Context F lf i) (zero : s.getReg .x19 = 0#64)
    (I : Ready F lf i s es 6 42 xs u x) :
    Run u (pure (x,xs ++ [x])) 9 0 (Done F lf i s es) := by
  obtain ⟨v,a,p,_,f,slots⟩ := writeSlot h (by decide) (by decide) I
  rw [if_pos rfl] at p
  obtain ⟨t,b,q,z,t25,g⟩ := popRun p h.hi h.align ((f.1 _ (by decide)).trans I.sp)
  have fg : Fr [.x1,.x5,.x19,.x25] [(addr lf i 6,addr lf i 6 + 24)] u t :=
    (f.weaken (by decide) (FtsOwn.Sub.refl _)).trans (g.weaken (by decide) (by simp [FtsOwn.Sub]))
  have st := (I.fr.trans (slotFrame h (by decide) f)).trans (g.weaken (by decide) (by simp [FtsOwn.Sub]))
  obtain ⟨_,_,lo,hi⟩ := h.atSlot (show 6 < 7 by decide)
  have keep : ∀ o < 128, v.getMem (W (F+o)) = u.getMem (W (F+o)) := fun o ho =>
    mem_nat f.2 (by have := h.hi; omega) (by simp; omega)
  refine Run.steps (a.trans b) le_rfl (Run.ret ?_)
  refine ⟨by rw [q,keep _ (by decide),I.ra],⟨(fg.1 _ ?_).trans I.nd.1,(fg.1 _ ?_).trans I.nd.2.1,
    (fg.1 _ ?_).trans I.nd.2.2⟩,⟨?_,st.2⟩,fun k hk => ?_,fun hi => ?_⟩
  · decide
  · decide
  · decide
  · intro r hr
    by_cases h19 : r = .x19
    · rw [h19,z,zero]
    by_cases h25 : r = .x25
    · rw [h25,t25,keep _ (by decide),I.old]
    exact st.1 _ (by simp [cl,h19,h25,hr])
  · exact (slots k hk).frame g.2 (by have := (h.atSlot hk).1; omega) (by simp)
  · exact pairKeep (by decide) (I.pair (by decide) hi) fg.2 (by simp; omega)

theorem saveM_run {r a b : Nat} (h : Context F lf i) (hp : s.pc = Sign.PC_CODE_SG_ht_leaf + 0x114#64)
    (sp : s.getReg .x2 = W F) (h8 : s.getReg .x8 = 3#64) (h18 : s.getReg .x18 = W lf)
    (h19 : s.getReg .x19 = 0#64) (h27 : s.getReg .x27 = W i) (h13 : s.getReg .x13 = headWord lf i)
    (nd : NodeRegs s .x10 .x11 .x12 x) (pre : FoldPre s 3 0 i es) (rt : Rt 3 i r a b) :
    Run s (Sparse.saveM (runM 3 0 lf i es) x) (125 + 6*r + b*42) 42 (Done F lf i s es) := by
  obtain ⟨t,z,I⟩ := enter h hp sp h8 h18 h27 h13 nd pre
  let c := r + b*8 + 16
  let d := r + b*2 + 16
  have eq : 125 + 6*r + b*42 = 20 + (c + (c + (c + (c + (c + (d + 9)))))) := by unfold c d; omega
  rw [eq]
  unfold Sparse.saveM
  refine Run.steps z (by decide) ?_
  refine Run.bind (K' := c + (c + (c + (c + (d + 9)))) ) (B' := 34)
    (cycle (n := 8) h (by decide) (by decide) rfl rt I) ?_
  intro t1 x1 I1
  refine Run.bind (K' := c + (c + (c + (d + 9)))) (B' := 26)
    (cycle (n := 8) h (by decide) (by decide) rfl rt I1) ?_
  intro t2 x2 I2
  refine Run.bind (K' := c + (c + (d + 9))) (B' := 18)
    (cycle (n := 8) h (by decide) (by decide) rfl rt I2) ?_
  intro t3 x3 I3
  refine Run.bind (K' := c + (d + 9)) (B' := 10)
    (cycle (n := 8) h (by decide) (by decide) rfl rt I3) ?_
  intro t4 x4 I4
  refine Run.bind (K' := d + 9) (B' := 2)
    (cycle (n := 8) h (by decide) (by decide) rfl rt I4) ?_
  intro t5 x5 I5
  refine Run.bind (K' := 9) (B' := 0)
    (cycle (n := 2) h (by decide) (by decide) rfl rt I5) ?_
  intro t6 x6 I6
  exact finish h h19 I6


end SparsePad

#print axioms SparsePad.saveM_run

end Alias29.Images.FieldTree
