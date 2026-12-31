import Alias29TreeSparseSave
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
set_option maxHeartbeats 1500000

theorem sparseChain {F lf : Nat} {cb : Word} {c : Nat} (cs : List Nat) (es : List Node) {r a b : Nat}
    (hR : Rt 3 c r a b) (s : MachineState) (hpc : s.pc = entSG.ht_leaf + 0x68#64)
    (h : LeafRegs s F 3 0 lf 0 cb c) (C : Context F lf c) (hcb : CBuf cb)
    (hcs : CoefAt s cb cs) (hP : FoldPre s 3 0 c es) :
    SimRun Sign.image s (Sparse.saveM (runM 3 0 lf c es) (startOf cs lf c)) (1565 + 6*r + b*42) (fun t y k =>
      t.pc = entSG.ht_leaf + 0x118#64 ∧ NodeRegs t .x10 .x11 .x12 y.1 ∧ RegsPreserved callerClob s t ∧
      MemEqOutside [(0x1000,0x1060),(0x3600,0x38d0),row lf c,(F-32,F),(F+104,F+128)] s t ∧
      (∀ j < 7, Nd t (SparseAt.addr lf c j) (y.2.getD j 0)) ∧ (foldA 3 ≤ c → PairBlk t 3 0 es) ∧
      Cost k (2195 + 6*r + b*42) 42) := by
  have hT := tree_entSG
  have hFhi' := C.hi
  have hF8 := C.align
  have hFlo := C.lo
  have hlf : lf < 4096 := lt_trans C.leaf (by decide)
  have hc' : c < 22 := C.ch
  have hl : 3 < 4 := by decide
  -- start value
  obtain ⟨s1, a1, p1, r1, m1, v1, w1⟩ := lfA_spec hT s hpc h hlf hc'
  obtain ⟨s2, a2, p2, ra2, r2, m2⟩ := call_step hT.ht_leaf_c0 s1 p1
  have R2 : RegsPreserved callerClob s s2 := r1.trans r2 (fun _ h => h) (by decide)
  have M2 : ∀ a, s2.getMem a = s.getMem a := fun a => (m2 a).trans (m1 a)
  have sp2 : (s2.getReg .x2).toNat = F := by rw [(h.keep R2).r2, BitVec.toNat_ofNat]; omega
  obtain ⟨s3, n3, y3, hn3, hy3, a3, v3, p3, r3, m3⟩ := polyAt_spec hT.field s2 p2 (L_MAX * (lf % 12) + c + 1) cb cs (by simp only [L_MAX]; omega) hcb
    (coef_keep (rs := []) (fun a _ => M2 a) hcs hcb (by simp)) ⟨by rw [sp2]; exact hF8, by rw [sp2]; omega, by rw [sp2]; unfold MEMORY_BYTES; omega⟩
    ((r2 _ (by decide)).trans v1) ((r2 _ (by decide)).trans w1)
  rw [ra2] at p3
  have R3 : RegsPreserved callerClob s s3 := R2.trans r3 (fun _ h => h) (fun _ h => h)
  have M3 : MemEqOutside [(F - 32, F)] s s3 := fun a ha => (m3 a (by rw [stk, sp2]; exact ha)).trans (M2 a)
  obtain ⟨s4, a4, p4, r4, m4, v4⟩ := lfB_spec hT s3 (by rw [p3, BitVec.add_assoc]; rfl) (h.keep R3) hl hlf hc' (by decide)
  have R4 : RegsPreserved callerClob s s4 := R3.trans r4 (fun _ h => h) (by decide)
  have M4 : MemEqOutside [(F - 32, F)] s s4 := fun a ha => (m4 a).trans (M3 a ha)
  have V4 : NodeRegs s4 .x10 .x11 .x12 (startOf cs lf c) :=
    ⟨(r4 _ (by decide)).trans v3.1, (r4 _ (by decide)).trans v3.2.1, (r4 _ (by decide)).trans v3.2.2⟩
  have A4 := ((a1.trans a2).trans a3).trans a4
  have P4 : FoldPre s4 3 0 c es := hP.keep hl (R4 _ (by decide)) M4 (by simp only [List.forall_mem_singleton]; omega)

  rw [if_pos rfl] at p4
  obtain ⟨s5,a5,p5,r5,m5,_,_,_,_⟩ := lfG_spec hT s4 p4 (h.keep R4)
  have R5 : RegsPreserved callerClob s s5 := R4.trans r5 (fun _ h => h) (by decide)
  have H := h.keep R5
  have run := SparsePad.saveM_run C p5 H.r2 H.r8 H.r18 H.r19 H.r27 ((r5 _ (by decide)).trans v4)
    ⟨(r5 _ (by decide)).trans V4.1,(r5 _ (by decide)).trans V4.2.1,(r5 _ (by decide)).trans V4.2.2⟩
    (P4.keep (rs := []) hl (r5 _ (by decide)) (fun a _ => m5 a) (by simp)) hR
  refine (SimRun.steps_then (A4.trans a5) run).conseq (by omega) ?_
  rintro t y k ⟨k1,⟨D,cost⟩,_,rfl⟩ _
  refine ⟨D.hp,D.nd,R5.trans D.fr.1 (fun _ h => h) (fun _ h => h),fun z hz => ?_,D.slots,D.pair,
    cost_mono (cost_add (cost_steps _ _) cost) (by omega) le_rfl⟩
  rw [D.fr.2 _ (by simp [SparsePad.changes,SparsePad.scratch] at hz ⊢; tauto),m5,M4 z (by simp at hz ⊢; tauto)]

open SparseAt (addr)

abbrev Hist := List (Node × List Node)
def withoutSlots (xs : Hist) := xs.map fun y => (y.1,y.1)
def leafArea (lf : Nat) := (addr lf 0 0,addr (lf+1) 0 0)
abbrev leafMem (F lf : Nat) := [(0x1000,0x1060),(0x1600,0x1780),(0x3600,0x38d0),leafArea lf,(F-32,F+128)]

/-- Use the current memory in the old invariant. The frame below tracks exactly the
additional checkpoint writes, and the saved registers still refer to the entry state. -/
def regStart (s t : MachineState) := {s with mem := t.mem}

structure Cached (F lf : Nat) (cb : Word) (s : MachineState) (i : Nat) (xs : Hist) (t : MachineState) : Prop where
  inv : LeafInv entSG F 3 0 lf 0 cb (regStart s t) i (withoutSlots xs) t
  mem : MemEqOutside (leafMem F lf) s t
  slots : ∀ j < i, ∀ k < 7, Nd t (addr lf j k) (((xs.getD j (0,[])).2).getD k 0)

theorem without_fst (xs : Hist) : (withoutSlots xs).map Prod.fst = xs.map Prod.fst := by
  rw [withoutSlots,List.map_map]; rfl

theorem Cached.len {F lf i : Nat} {s t : MachineState} {cb : Word} {xs : Hist} (I : Cached F lf cb s i xs t) :
    xs.length = i := by simpa [withoutSlots] using I.inv.len

theorem cached_step {F lf : Nat} {cb : Word} (cs : List Nat) (s : MachineState)
    (hlf : lf < htN 3) (hF8 : F%8 = 0) (hFlo : 0xfcfb00 ≤ F) (hFhi : F+128 ≤ 2^24)
    (hcb : CBuf cb) (hcs : CoefAt s cb cs)
    (i : Nat) (xs : Hist) (t : MachineState) (hi : i < htL 3) (J : Cached F lf cb s i xs t)
    (es : List Node) (hes : foldA 3 ≤ i → es = (xs.map Prod.fst).take (foldA 3)) {r a b : Nat} (hR : Rt 3 i r a b) :
    SimRun Sign.image t (Sparse.saveM (runM 3 0 lf i es) (startOf cs lf i)) (1575+6*r+b*42)
      (fun u y c => Cached F lf cb s (i+1) (xs ++ [y]) u ∧ Cost c (2205+6*r+b*42) 42) := by
  have I := J.inv
  have C : Context F lf i := ⟨hF8,hFlo,hFhi,hlf,hi⟩
  have pre : FoldPre t 3 0 i es := fun h => by rw [hes h,← without_fst]; exact I.pre (by decide) h
  have hb : cb.toNat = 0x5c00 ∨ cb.toNat = 0x6000 ∨ cb.toNat = 0x6400 := by rcases hcb with rfl | rfl | rfl <;> decide
  have lf' : lf < 412 := hlf
  have i' : i < 22 := hi
  have run := sparseChain cs es hR t (by rw [I.pc,if_pos hi]) I.regs C hcb
    (coef_keep J.mem hcs hcb (by simp [leafMem,leafArea,addr]; omega)) pre
  refine (SimRun.then_steps_var (M := 10) run ?_).conseq (by omega) (fun _ _ _ h _ => h)
  rintro u y c ⟨p1,n1,r1,m1,o1,oP,c1⟩ _
  obtain ⟨v,st,p2,r2,m2,x27,x24,g0,g1⟩ := lfH_spec tree_entSG u p1 (I.regs.keep r1) hi (by decide)
  refine ⟨10,10,v,le_rfl,st,?_,cost_mono (cost_add c1 (cost_steps _ _)) (by omega) (by omega)⟩
  have R := I.regs.keep r1
  have k : ∀ r, r ∉ [Reg.x5, .x6, .x24, .x27] → v.getReg r = u.getReg r := r2
  have M : ∀ z : Word, (z.toNat < 0x1000 ∨ 0x1060 ≤ z.toNat) →
      (z.toNat < 0x3600 ∨ 0x38d0 ≤ z.toNat) → (z.toNat < 0x1610+16*i ∨ 0x1620+16*i ≤ z.toNat) →
      (z.toNat < F-32 ∨ F ≤ z.toNat) → (z.toNat < F+104 ∨ F+128 ≤ z.toNat) →
      (z.toNat < addr lf i 0 ∨ addr lf i 0 + 224 ≤ z.toNat) → v.getMem z = t.getMem z := by
    intro z h1 h2 h3 h4 h5 h6
    rw [m2 z (by simp only [List.forall_mem_singleton]; exact h3), m1 z]
    exact List.forall_mem_cons.mpr ⟨h1,List.forall_mem_cons.mpr ⟨h2,List.forall_mem_cons.mpr
      ⟨h6,List.forall_mem_cons.mpr ⟨h4,List.forall_mem_singleton.mpr h5⟩⟩⟩⟩
  have hlen := I.len
  have len := J.len
  refine ⟨?_,fun z hz => ?_,fun j hj k' hk => ?_⟩
  · rw [show withoutSlots (xs ++ [y]) = withoutSlots xs ++ [(y.1,y.1)] by simp [withoutSlots]]
    refine ⟨p2,⟨(k _ (by decide)).trans R.r2,(k _ (by decide)).trans R.r8,(k _ (by decide)).trans R.r9,
      (k _ (by decide)).trans R.r18,(k _ (by decide)).trans R.r19,(k _ (by decide)).trans R.r20,
      (k _ (by decide)).trans R.r21,(k _ (by decide)).trans R.r22,x27⟩,by simp [hlen],?_,
      (I.keep.trans r1 (fun _ h => h) (by decide)).trans r2 (fun _ h => h) (by decide),fun _ _ => rfl,
      fun p hp => ?_,fun j hj => ?_,fun n h1 h2 h3 => ?_,fun h => absurd rfl h,fun h => ?_⟩
    · rw [x24,r1 .x24 (by decide),I.hi,n1.2.2,List.map_append,List.map_singleton,
        ← hiMaskOf_or_append _ _ (by rw [List.length_map]; omega),List.length_map,hlen]
    · have h104 : p.2 ≤ 96 := by revert p; decide
      rw [M _ (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES]; omega) (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES]; omega) (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES]; omega) (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES]; omega)
        (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES]; omega) (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES]; unfold addr; omega),I.saved p hp]; rfl
    · rw [getD_snoc _ _ _ _ (by omega),hlen]
      split_ifs with h
      · rw [M _ (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES]; omega) (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES]; omega) (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES]; omega) (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES]; omega) (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES]; omega) (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES]; unfold addr; omega),
          M _ (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES]; omega) (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES]; omega) (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES]; omega) (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES]; omega) (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES]; omega) (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES]; unfold addr; omega)]
        exact I.ends j h
      · obtain rfl : j = i := by omega
        exact ⟨g0.trans n1.1,g1.trans n1.2.1⟩
    · rw [M _ (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES]; omega) (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES]; omega) (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES]; omega) (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES]; omega) (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES]; omega) (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES]; unfold addr; omega)]
      exact I.zero n (by omega) h2 h3
    · rw [List.map_append,List.take_append_of_le_length (by rw [List.length_map]; omega),without_fst,← hes (by omega)]
      exact pairKeep (by decide) (oP (by omega)) m2 (by simp only [List.forall_mem_singleton]; omega)
  · have hh := hz
    simp [leafMem,leafArea,addr] at hh
    exact (M z (by omega) (by omega) (by omega) (by omega) (by omega) (by unfold addr; omega)).trans (J.mem z hz)
  · rw [getD_snoc _ _ _ _ (by omega),len]
    split_ifs with h
    · have mv : MemEqOutside [(0x1000,0x38d0),row lf i,(F-32,F+128)] t v := by
        intro z hz
        simp [row] at hz
        exact M z (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      exact (J.slots j h k' hk).frame mv (by unfold addr; omega) (by simp [row,addr]; omega)
    · obtain rfl : j = i := by omega
      exact (o1 k' hk).frame m2 (by unfold addr; omega) (by simp [addr]; omega)


#print axioms cached_step

end Alias29.Images.FieldTree
