import Alias29TreeSparseLoops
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
open SparsePad (W Context row)
open FtsOwn (Nd)
set_option maxHeartbeats 1200000
open SparseAt (addr)
theorem sparseLeaf (s : MachineState) (hpc : s.pc = entSG.ht_leaf)
    (lf : Nat) (cs : List Nat) (cb : Word) (hlf : lf < htN 3) (hcb : CBuf cb)
    (hcs : CoefAt s cb cs) (hsp : StackOK s 160) (hcache : 0xfcfb00+160 ≤ (s.getReg .x2).toNat)
    (ha0 : s.getReg .x10 = 3#64) (ha1 : s.getReg .x11 = 0#64)
    (ha2 : s.getReg .x12 = W lf) (ha3 : s.getReg .x13 = 0#64) (ha4 : s.getReg .x14 = W (htL 3))
    (ha5 : s.getReg .x15 = W (htW 3 - 1)) (ha6 : s.getReg .x16 = cb) :
    SimRun Sign.image s (Sparse.leafM lf cs) 60500 (fun t r c =>
      Ret s t callerClob [(0x1000,0x1060),(0x1600,0x1780),(0x3600,0x38d0),leafArea lf,stk s 160] ∧
      NodeRegs t .x10 .x11 .x12 r.1.1 ∧ InLeaf 3 r.1.1 ∧ slotsAt t lf r.2 ∧ Cost c 74400 926) := by
  obtain ⟨sp8,_,sphi⟩ := hsp
  obtain ⟨F,hF⟩ : ∃ F, (s.getReg .x2).toNat = F+128 := ⟨(s.getReg .x2).toNat-128,by omega⟩
  have hx2 : s.getReg .x2 = W (F+128) := by rw [← hF,W,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  rw [hF] at sp8 sphi
  have hmb : MEMORY_BYTES = 16777216 := rfl
  have hlo : 0xfcfb00 ≤ F := by omega
  have hi : F+128 ≤ 2^24 := sphi
  have hl : lf < 412 := hlf
  obtain ⟨t,a1,p1,r1,m1,R1,x24,S1,z1⟩ := lfP_spec (l := 3) (tree := 0) (sv := 0) tree_entSG s hpc hx2 (by omega) (by omega) sphi ha0 ha1 ha2 ha3 ha4 ha5 ha6
  have I0 : Cached F lf cb s 0 [] t := by
    refine ⟨⟨p1,R1,rfl,x24,r1,fun _ _ => rfl,S1,fun _ h => absurd h (by omega),fun n h1 h2 h3 => z1 n (by omega) h2 h3,
      fun h => absurd rfl h,fun h => absurd h (by decide)⟩,m1.mono fun a ha => ?_,fun _ h => absurd h (by omega)⟩
    simp [leafMem] at ha ⊢
    omega
  have loop1 := lowLoop cs hlf (by omega) hlo hi hcb hcs t I0
  have eq : Sparse.leafM lf cs = (seqM (lowSave lf cs) (foldA 3) 0 >>= fun ws =>
      seqM (highSave lf cs (ws.map Prod.fst)) 3 (foldA 3) >>= fun ys =>
      hQuery (wireFoldLeaf 3 0 lf (ys.map Prod.fst)) >>= fun ans => leafFinM 3 0 lf ans >>= fun nd =>
      pure ((nd,(ws ++ ys).map Prod.fst),(ws ++ ys).map Prod.snd)) := rfl
  rw [eq]
  refine steps_run (m := 19*2655 + ((1575+6*221+25*42 + 2*(1575+6*45+25*42)) + 84)) a1 ?_ (by decide)
  refine SimRun.bind_flat (m₂ := (1575+6*221+25*42 + 2*(1575+6*45+25*42)) + 84) loop1 ?_
  rintro t1 ws c1 ⟨I1,hc1,rw1⟩ _
  have loop2 := highLoop cs hlf (by omega) hlo hi hcb hcs t1 ws I1
  refine SimRun.bind_flat (m₂ := 84) loop2 ?_
  rintro u ys c ⟨I,hc,rw2⟩ _
  have hys : ((withoutSlots (ws ++ ys)).drop (foldA 3)).map Prod.fst = ys.map Prod.fst := by
    rw [List.map_drop,without_fst,← List.map_drop,← I1.len,List.drop_left]
  have tail := (leafTail_spec (F := F) (l := 3) (lf := lf) (tree := 0) (sv := 0) (cb := cb) tree_entSG dbl_entSG (regStart s u) (by decide) (by omega) (by omega) (by omega) sphi (by decide)
    (fun h => absurd rfl h) hx2 (withoutSlots (ws ++ ys)) u I.inv).map
    (fun nd => ((nd,(ws ++ ys).map Prod.fst),(ws ++ ys).map Prod.snd))
  rw [map_eq_bind_pure_comp,bind_assoc,hys] at tail
  refine tail.conseq le_rfl ?_
  rintro v r c2 ⟨nd,⟨q1,q2,q3,q4,qi,_,q6⟩,rfl⟩ _
  refine ⟨⟨q1,q2,fun a ha => ?_⟩,q4,qi,fun j hj k hk => ?_,?_⟩
  · simp [stk,hF] at ha
    exact (q3 a (by simp [saveR]; omega)).trans (I.mem a (by simp [leafMem]; omega))
  · have e : ((ws ++ ys).map Prod.snd).getD j [] = ((ws ++ ys).getD j (0,[])).2 := by
      rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,List.getElem?_map]; cases (ws ++ ys)[j]? <;> rfl
    change InChain (Sparse.read ((ws ++ ys).map Prod.snd) j k) ∧ Nd v _ (Sparse.read ((ws ++ ys).map Prod.snd) j k)
    unfold Sparse.read
    rw [e]
    have hmem : (ws ++ ys).getD j (0,[]) ∈ ws ++ ys := by
      rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by rw [I.len]; exact hj)]
      exact List.getElem_mem ..
    have valid : validHist ((ws ++ ys).getD j (0,[])) := (List.mem_append.mp hmem).elim (rw1 _) (rw2 _)
    change j < 22 at hj
    exact ⟨getD_in (L := ((ws ++ ys).getD j (0,[])).2) zero_chain valid k,(I.slots j hj k hk).frame (s := u) q3
      (by unfold addr; omega) (by simp [saveR,addr]; omega)⟩
  · exact cost_mono (cost_add (cost_steps _ _) (cost_add hc1 (cost_add hc q6))) (by decide) (by decide)

#print axioms sparseLeaf

end Alias29.Images.FieldTree
