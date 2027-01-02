import Alias29SymIrAbbrev
import Alias29TreeSparseTools
/- Adapted from 2756 Match/Machine/TreeLeafField and S2795/Machine helpers. -/
namespace Alias29.Images.FieldTree
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.SymIr
open ShrincsGolfCandidate.S2795.Machine.Base Startup Dp
set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
open ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme
open Pk (hashBufRange writeHash_getMem_ne writeHash_getMem_words writeHash_regsPreserved)
open Alias29.Images.Tree (htN below_sp coefBufA coefBufB)
open Alias29.Images.Tree (shl_ofNat)
namespace SparsePad
open FtsOwn
def CODE_open_pad := unpack 32 36 Sections.CODE_open_pad
open SparseAt (addr)
variable {s u v : MachineState} {lf i F k : Nat}
abbrev W (n : Nat) := BitVec.ofNat 64 n
abbrev pc (n : Nat) := Sign.PC_CODE_open_pad + W (4*n)
abbrev cut (i n : Nat) := (CODE_open_pad.drop i).take n

theorem block {i n : Nat} {r : Result} (b : symRun {} (cut i n) (pc i) 60 = some r)
    (len : i + n ≤ CODE_open_pad.length) (hp : s.pc = pc i) (h : r.obligs s) :
    Steps Sign.image s r.steps r.cycles (r.toState s) :=
  symRun_sound b (CodeAt.sub Sections.sign_CODE_open_pad_at i n len) s hp h

abbrev saveB.res : Result :=
  ⟨⟨RegFile.init, [((mA .x19 16), (eR .x12)), ((mA .x19 8), (eR .x11)), ((mA .x19 0), (eR .x10))], [.valid (mA .x19 16) 8, .valid (mA .x19 8) 8, .valid (mA .x19 0) 8]⟩, (eC 0x345c), .endOfCode, 3, 3⟩
theorem saveB : (symRun {} (cut 14 3) (pc 14) 60) = some saveB.res := by rfl
abbrev checkB.res : Result :=
  ⟨⟨{ RegFile.init with r5 := (eC 42) }, [], []⟩, (.ite .eq (eR .x25) (eC 42) (eC 0x3494) (eC 0x3464)), .branch, 2, 2⟩
theorem checkB : (symRun {} (cut 17 2) (pc 17) 60) = some checkB.res := by rfl
abbrev loadB.res : Result :=
  let e0 := (bS (eR .x5) (eR .x25))
  ⟨⟨{ RegFile.init with r6 := (eC 8), r13 := (.ld (bA (eR .x2) (eC 112))), r14 := (eC 0), r15 := (eR .x25), r16 := e0, r17 := (eC 0) }, [], [.valid (mA .x2 112) 8]⟩, (.ite .ltu e0 (eC 8) (eC 0x3484) (eC 0x3480)), .branch, 7, 7⟩
theorem loadB : (symRun {} (cut 19 7) (pc 19) 60) = some loadB.res := by rfl
abbrev clipB.res : Result :=
  ⟨⟨{ RegFile.init with r16 := (eC 8) }, [], []⟩, (eC 0x3484), .endOfCode, 1, 1⟩
theorem clipB : (symRun {} (cut 26 1) (pc 26) 60) = some clipB.res := by rfl
abbrev nextB.res : Result :=
  ⟨⟨{ RegFile.init with r19 := (bA (eR .x19) (eC 32)), r25 := (bA (eR .x25) (eR .x16)) }, [], []⟩, (eC 0x348c), .endOfCode, 2, 2⟩
theorem nextB : (symRun {} (cut 27 2) (pc 27) 60) = some nextB.res := by rfl
abbrev jumpB.res : Result :=
  ⟨⟨RegFile.init, [], []⟩, (eC 0x3450), .jump, 1, 1⟩
theorem jumpB : (symRun {} (cut 30 1) (pc 30) 60) = some jumpB.res := by rfl
abbrev popB.res : Result :=
  let e0 := (bA (eR .x2) (eC 104))
  let e1 := (.ld e0)
  ⟨⟨{ RegFile.init with r1 := e1, r19 := (eC 0), r25 := (.ld (bA (eR .x2) (eC 120))) }, [], [.valid (mA .x2 104) 8, .valid (mA .x2 120) 8]⟩, (bN e1 (eC 0xfffffffffffffffe)), .jump, 4, 4⟩
theorem popB : (symRun {} (cut 31 4) (pc 31) 60) = some popB.res := by rfl
abbrev startB.res : Result :=
  let e0 := (bM (eR .x18) (eC 22))
  let e1 := (bA e0 (eR .x27))
  let e2 := (bM e1 (eC 224))
  ⟨⟨{ RegFile.init with r5 := e2, r6 := (eC 224), r19 := (bA e2 (eC 0xde0000)), r25 := (eC 0) }, [], []⟩, (eC 0x3450), .endOfCode, 8, 14⟩
theorem startB : (symRun {} (cut 6 8) (pc 6) 60) = some startB.res := by rfl
abbrev pushB.res : Result :=
  ⟨⟨RegFile.init, [((mA .x2 120), (eR .x25)), ((mA .x2 112), (eR .x13)), ((mA .x2 104), (eR .x1))], [.valid (mA .x2 120) 8, .valid (mA .x2 112) 8, .valid (mA .x2 104) 8]⟩, (eC 0x3430), .endOfCode, 3, 3⟩
theorem pushB : (symRun {} (cut 3 3) (pc 3) 60) = some pushB.res := by rfl
abbrev entryB.res : Result :=
  ⟨⟨{ RegFile.init with r5 := (eC 3) }, [], []⟩, (.ite .eq (eR .x8) (eC 3) (eC 0x3424) (eC 0x3420)), .branch, 2, 2⟩
theorem entryB : (symRun {} (cut 0 2) (pc 0) 60) = some entryB.res := by rfl

theorem saveRun {a : Nat} {x : Node} (hi : a + 24 ≤ 2^24) (al : a % 8 = 0)
    (hp : s.pc = pc 14) (h19 : s.getReg .x19 = W a) (h : NodeRegs s .x10 .x11 .x12 x) :
    ∃ t, Steps Sign.image s 3 3 t ∧ t.pc = pc 17 ∧ Nd t a x ∧ Fr [] [(a,a+24)] s t := by
  have hm := store3 (s := s) (t := saveB.res.toState s) (a := a) (nd := x) (fun _ => rfl)
    (by omega) (by simp only [Result.toState_getReg, Result.toState_pc, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, CmpOp.eval, RegFile.get, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, h19,W,bv_ofNat_add,Nat.add_zero]) (by simp only [Result.toState_getReg, Result.toState_pc, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, CmpOp.eval, RegFile.get, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, h19,W,bv_ofNat_add])
    (by simp only [Result.toState_getReg, Result.toState_pc, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, CmpOp.eval, RegFile.get, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, h19,W,bv_ofNat_add]) h.1 h.2.1 h.2.2
  refine ⟨_,block saveB (by decide) hp ?_,rfl,hm.1,SymState.regsPreserved rfl _ _,hm.2⟩
  simp only [Result.toState_getReg, Result.toState_pc, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, CmpOp.eval, RegFile.get, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, saveB.res,h19,W,bv_ofNat_add]
  refine ⟨?_,?_,?_⟩ <;> exact av8 (by omega) (by omega)

theorem checkRun {j : Nat} (hj : j ≤ 42) (hp : s.pc = pc 17) (h25 : s.getReg .x25 = W j) :
    ∃ t, Steps Sign.image s 2 2 t ∧ t.pc = (if j = 42 then pc 31 else pc 19) ∧
      t.getReg .x5 = 42#64 ∧ Fr [.x5] [] s t := by
  refine ⟨_,block checkB (by decide) hp trivial,?_,rfl,frR rfl rfl _⟩
  simp only [Result.toState_getReg, Result.toState_pc, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, CmpOp.eval, RegFile.get, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, checkB.res,h25,W]
  interval_cases j <;> decide

theorem loadRun {j : Nat} (hj : j < 42) (hm : F + 128 ≤ 2^24) (ha : F % 8 = 0)
    (hp : s.pc = pc 19) (sp : s.getReg .x2 = W F) (h5 : s.getReg .x5 = 42#64)
    (h25 : s.getReg .x25 = W j) :
    ∃ t, Steps Sign.image s 7 7 t ∧ t.pc = (if 42-j < 8 then pc 27 else pc 26) ∧
      t.getReg .x13 = s.getMem (W (F+112)) ∧ t.getReg .x14 = 0#64 ∧
      t.getReg .x15 = W j ∧ t.getReg .x16 = W (42-j) ∧ t.getReg .x17 = 0#64 ∧
      Fr [.x6,.x13,.x14,.x15,.x16,.x17] [] s t := by
  refine ⟨_,block loadB (by decide) hp ?_,?_,?_,rfl,?_,?_,rfl,frR rfl rfl _⟩
  · simp only [Result.toState_getReg, Result.toState_pc, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, CmpOp.eval, RegFile.get, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, loadB.res,sp,W,bv_ofNat_add]; exact av8 (by omega) (by omega)
  · simp only [Result.toState_getReg, Result.toState_pc, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, CmpOp.eval, RegFile.get, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, loadB.res,h5,h25,W]; interval_cases j <;> decide
  · simp only [Result.toState_getReg, Result.toState_pc, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, CmpOp.eval, RegFile.get, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, loadB.res,sp,W,bv_ofNat_add]
  · simp only [Result.toState_getReg, Result.toState_pc, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, CmpOp.eval, RegFile.get, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, loadB.res,h25,BitVec.add_zero]
  · simp only [Result.toState_getReg, Result.toState_pc, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, CmpOp.eval, RegFile.get, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, loadB.res,h5,h25,W]; apply BitVec.eq_of_toNat_eq; simp; omega

theorem clipRun {j : Nat} (hp : s.pc = (if j < 8 then pc 27 else pc 26))
    (h16 : s.getReg .x16 = W j) :
    ∃ t n, n ≤ 1 ∧ Steps Sign.image s n n t ∧ t.pc = pc 27 ∧ t.getReg .x16 = W (min 8 j) ∧ Fr [.x16] [] s t := by
  split_ifs at hp with h
  · exact ⟨s,0,by decide,Steps.refl _,hp,by rwa [Nat.min_eq_right (by omega)],Fr.refl ..⟩
  · exact ⟨_,1,le_rfl,block clipB (by decide) hp trivial,rfl,by rw [Nat.min_eq_left (by omega)]; rfl,frR rfl rfl _⟩

theorem nextRun {a j n : Nat} (hp : s.pc = pc 27) (h19 : s.getReg .x19 = W a)
    (h25 : s.getReg .x25 = W j) (h16 : s.getReg .x16 = W n) :
    ∃ t, Steps Sign.image s 2 2 t ∧ t.pc = pc 29 ∧ t.getReg .x19 = W (a + 32) ∧
      t.getReg .x25 = W (j+n) ∧ Fr [.x19,.x25] [] s t := by
  refine ⟨_,block nextB (by decide) hp trivial,rfl,?_,?_,frR rfl rfl _⟩ <;>
    simp only [Result.toState_getReg, Result.toState_pc, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, CmpOp.eval, RegFile.get, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, nextB.res,h19,h25,h16,W,bv_ofNat_add]

theorem jumpRun (hp : s.pc = pc 30) :
    ∃ t, Steps Sign.image s 1 1 t ∧ t.pc = pc 14 ∧ Fr [] [] s t :=
  ⟨_,block jumpB (by decide) hp trivial,rfl,frR rfl rfl _⟩

theorem popRun (hp : s.pc = pc 31) (hm : F + 128 ≤ 2^24) (ha : F % 8 = 0) (sp : s.getReg .x2 = W F) :
    ∃ t, Steps Sign.image s 4 4 t ∧ t.pc = s.getMem (W (F+104)) &&& ~~~1#64 ∧
      t.getReg .x19 = 0#64 ∧ t.getReg .x25 = s.getMem (W (F+120)) ∧ Fr [.x1,.x19,.x25] [] s t := by
  refine ⟨_,block popB (by decide) hp ?_,?_,rfl,?_,frR rfl rfl _⟩
  · simp only [Result.toState_getReg, Result.toState_pc, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, CmpOp.eval, RegFile.get, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, popB.res,sp,W,bv_ofNat_add]
    refine ⟨?_,?_⟩ <;> exact av8 (by omega) (by omega)
  all_goals simp only [Result.toState_getReg, Result.toState_pc, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, CmpOp.eval, RegFile.get, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, popB.res,sp,W,bv_ofNat_add,BitVec.add_zero] <;> rfl

theorem startRun (_hl : lf < htN 3) (_hi : i < htL 3) (hp : s.pc = pc 6)
    (h18 : s.getReg .x18 = W lf) (h27 : s.getReg .x27 = W i) :
    ∃ t, Steps Sign.image s 8 14 t ∧ t.pc = pc 14 ∧ t.getReg .x19 = W (addr lf i 0) ∧
      t.getReg .x25 = 0#64 ∧ Fr [.x5,.x6,.x19,.x25] [] s t := by
  refine ⟨_,block startB (by decide) hp trivial,rfl,?_,rfl,frR rfl rfl _⟩
  simp only [Result.toState_getReg, Result.toState_pc, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, CmpOp.eval, RegFile.get, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, startB.res,h18,h27,W,addr,bv_ofNat_mul,bv_ofNat_add]
  congr 1
  omega

theorem pushRun (hp : s.pc = pc 3) (hm : F + 128 ≤ 2^24) (ha : F % 8 = 0) (sp : s.getReg .x2 = W F) :
    ∃ t, Steps Sign.image s 3 3 t ∧ t.pc = pc 6 ∧
      t.getMem (W (F+104)) = s.getReg .x1 ∧ t.getMem (W (F+112)) = s.getReg .x13 ∧
      t.getMem (W (F+120)) = s.getReg .x25 ∧ Fr [] [(F+104,F+128)] s t := by
  have q : ∀ i j : Nat, i < 128 → j < 128 → i ≠ j → W (F+i) ≠ W (F+j) :=
    fun i j hi hj h => by rw [ne_eq,W,W,ofNat_inj (by omega) (by omega)]; omega
  refine ⟨_,block pushB (by decide) hp ?_,rfl,?_,?_,?_,SymState.regsPreserved rfl _ _,?_⟩
  · simp only [Result.toState_getReg, Result.toState_pc, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, CmpOp.eval, RegFile.get, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, pushB.res,sp,W,bv_ofNat_add]
    refine ⟨?_,?_,?_⟩ <;> exact av8 (by omega) (by omega)
  · unfold W at q sp
    simp only [W,Result.toState_getMem,pushB.res,memEval,Addr.eval,E.eval,sp,bv_ofNat_add]
    simp [q]
  · unfold W at q sp
    simp only [W,Result.toState_getMem,pushB.res,memEval,Addr.eval,E.eval,sp,bv_ofNat_add]
    simp [q]
  · simp only [W,Result.toState_getMem,pushB.res,memEval,Addr.eval,E.eval,sp,bv_ofNat_add,if_true]
  · apply Pk.SymState.memEqOutside s _
    intro kv hkv y hy
    simp only [pushB.res,List.mem_cons,List.not_mem_nil,or_false] at hkv
    have := hy _ List.mem_cons_self
    rcases hkv with rfl | rfl | rfl <;> rintro rfl <;>
      simp only [Addr.eval,E.eval,sp,W,bv_ofNat_add,BitVec.toNat_ofNat] at this <;> omega

theorem entryRun (hp : s.pc = Sign.PC_CODE_SG_ht_leaf + 0x114#64) (h8 : s.getReg .x8 = 3#64) :
    ∃ t, Steps Sign.image s 3 3 t ∧ t.pc = pc 3 ∧ t.getReg .x1 &&& ~~~1#64 = Sign.PC_CODE_SG_ht_leaf + 0x118#64 ∧
      Fr [.x1,.x5] [] s t := by
  obtain ⟨u,a,p,r,g,m⟩ := call_step SparseAt.calls.1 s hp
  have u8 := (g .x8 (by decide)).trans h8
  have b := block entryB (by decide) (show u.pc = pc 0 from p) trivial
  have f : Fr [.x5] [] u (entryB.res.toState u) := frR rfl rfl _
  refine ⟨_,a.trans b,?_,?_,g.trans f.1 (by decide) (by decide),fun z _ => m z⟩
  · simp only [Result.toState_getReg, Result.toState_pc, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, CmpOp.eval, RegFile.get, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, entryB.res,u8]; decide
  · rw [f.1 .x1 (by decide),r]; rfl


end SparsePad

#print axioms SparsePad.entryRun

end Alias29.Images.FieldTree
