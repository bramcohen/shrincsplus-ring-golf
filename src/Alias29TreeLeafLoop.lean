import Alias29TreeLeafOne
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
theorem getD_snoc {α : Type} (xs : List α) (a d : α) (j : Nat) (hj : j < xs.length + 1) :
    (xs ++ [a]).getD j d = if j < xs.length then xs.getD j d else a := by
  split_ifs with h
  · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left h]
  · obtain rfl : j = xs.length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl, Nat.sub_self]; rfl

/-- Where the opened values go. -/
def saveR (sv L : Nat) : Nat × Nat := if sv = 0 then (0, 0) else (sv, sv + 32 * L)

/-- Before chain `i`: `s` is the state at the entry of `ht_leaf`, `xs` the chains that are done. -/
structure LeafInv (T : TreeEnt) (F l tree lf sv : Nat) (cb : Word) (s : MachineState) (i : Nat) (xs : List (Node × Node)) (t : MachineState) : Prop where
  pc : t.pc = T.ht_leaf + if i < htL l then 0x68#64 else 0x140#64
  regs : LeafRegs t F l tree lf sv cb i
  len : xs.length = i
  hi : t.getReg .x24 = BitVec.ofNat 64 (hiMaskOf (xs.map Prod.fst))
  keep : RegsPreserved leafAll s t
  mem : MemEqOutside [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), saveR sv (htL l), (F - 32, F + 128)] s t
  saved : FrameSaved leafSave F s t
  ends : ∀ j < i, t.getMem (BitVec.ofNat 64 (0x1610 + 16 * j)) = nodeLo0 (xs.getD j 0).1 ∧ t.getMem (BitVec.ofNat 64 (0x1618 + 16 * j)) = nodeLo1 (xs.getD j 0).1
  zero : ∀ n, 0x1610 + 16 * i ≤ n → n < 0x1780 → n % 8 = 0 → t.getMem (BitVec.ofNat 64 n) = 0#64
  opened : sv ≠ 0 → ∀ j < i, NodeAt t (BitVec.ofNat 64 (sv + 32 * j)) (xs.getD j 0).2
  pair : foldA l < i → PairBlk t l tree ((xs.map Prod.fst).take (foldA l))

/-- What chain `i` needs. -/
theorem LeafInv.pre {T : TreeEnt} {F l tree lf sv : Nat} {cb : Word} {s : MachineState} {i : Nat} {xs : List (Node × Node)} {t : MachineState} (hl : l < 4)
    (I : LeafInv T F l tree lf sv cb s i xs t) : FoldPre t l tree i ((xs.map Prod.fst).take (foldA l)) := fun hi => by
  obtain ⟨hL1, hL2, -, -, hA, hM⟩ := htL_bd hl
  have hlen := I.len
  refine ⟨by rw [List.length_take, List.length_map]; omega, ?_⟩
  split_ifs with h
  · have e : (xs.map Prod.fst).take (foldA l) = xs.map Prod.fst := List.take_of_length_le (by rw [List.length_map]; omega)
    rw [e]
    refine ⟨fun j hj => ?_, I.hi⟩
    by_cases h1 : j < i
    · have g : (xs.map Prod.fst).getD j 0 = (xs.getD j 0).1 := by
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (by omega)]; rfl
      rw [g]; exact I.ends j h1
    · rw [getD_default _ _ (by rw [List.length_map]; omega), show nodeLo0 0 = 0#64 from rfl, show nodeLo1 0 = 0#64 from rfl]
      have : htL l % 21 ≤ 1 := by omega
      exact ⟨I.zero _ (by omega) (by omega) (by omega), I.zero _ (by omega) (by omega) (by omega)⟩
  · exact I.pair (by omega)

theorem leafLoop_step {image : Image} {T : TreeEnt} {pad : Word} (hT : TreeLayout image T pad) {F l tree lf sv : Nat} {cb : Word} (route : FullRoute image T l) (cs ds : List Nat) (s : MachineState)
    (hl : l < 4) (hlf : lf < 4096) (hF8 : F % 8 = 0) (hFlo : 0x200020 ≤ F) (hFhi : F + 128 ≤ MEMORY_BYTES) (hsv8 : sv % 8 = 0) (hsv : sv + 704 ≤ 0x3600)
    (hcb : CBuf cb) (hcs : CoefAt s cb cs) (hds : ∀ c, ds.getD c 0 < htW l) (hw : sv ≠ 0 → 0x2000 ≤ sv ∧ WDigs s ds (htL l))
    (i : Nat) (xs : List (Node × Node)) (t : MachineState) (hi : i < htL l) (I : LeafInv T F l tree lf sv cb s i xs t) (es : List Node)
    (hes : foldA l ≤ i → es = (xs.map Prod.fst).take (foldA l)) {r a b : Nat} (hR : Rt l i r a b) :
    SimRun image t (oneChainM l tree lf cs ds es i) (1480 + 2 * r + a * (htW l - 1)) (fun u y c => LeafInv T F l tree lf sv cb s (i + 1) (xs ++ [y]) u ∧
      Cost c (2080 + 2 * r + b * (htW l - 1)) (htW l - 1)) := by
  obtain ⟨hL1, hL2, hW1, hW2, _⟩ := htL_bd hl
  have pre : FoldPre t l tree i es := fun h => by rw [hes h]; exact I.pre hl h
  have hFhi' := hFhi
  unfold MEMORY_BYTES at hFhi'
  have hb : cb.toNat = 0x5c00 ∨ cb.toNat = 0x6000 ∨ cb.toNat = 0x6400 := by rcases hcb with rfl | rfl | rfl <;> decide
  have sR : sv = 0 ∧ saveR sv (htL l) = (0, 0) ∧ slotR sv i = (0, 0) ∨
      0x2000 ≤ sv ∧ saveR sv (htL l) = (sv, sv + 32 * htL l) ∧ slotR sv i = (sv + 32 * i, sv + 32 * i + 32) := by
    by_cases h0 : sv = 0
    · left; simp [saveR, slotR, h0]
    · right; simp [saveR, slotR, h0, (hw h0).1]
  have run := oneChain_spec hT route cs ds es hR t (by rw [I.pc, if_pos hi]) I.regs hl hlf hi hF8 hFlo hFhi hsv8 hsv hcb
    (coef_keep I.mem hcs hcb (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
                                 rcases sR with ⟨_, e, _⟩ | ⟨_, e, _⟩ <;> rw [e] <;> omega)) (hds i)
    (fun h0 => ⟨(hw h0).1, wdigs_keep I.mem (hw h0).2 hL2 (by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      rcases sR with ⟨_, e, _⟩ | ⟨_, e, _⟩ <;> rw [e] <;> omega)⟩) pre
  refine (SimRun.then_steps_var (M := 10) run ?_).conseq (by omega) (fun _ _ _ h _ => h)
  rintro u y c ⟨p1, n1, r1, m1, o1, oP, c1⟩ _
  obtain ⟨v, st, p2, r2, m2, x27, x24, g0, g1⟩ := lfH_spec hT u p1 (I.regs.keep r1) hi hL2
  refine ⟨10, 10, v, le_rfl, st, ?_, cost_mono (cost_add c1 (cost_steps _ _)) (by omega) (by omega)⟩
  have R := I.regs.keep r1
  have k : ∀ r, r ∉ [Reg.x5, .x6, .x24, .x27] → v.getReg r = u.getReg r := r2
  -- memory seen from `t`
  have M : ∀ a : Word, (a.toNat < 0x1000 ∨ 0x1060 ≤ a.toNat) → (a.toNat < 0x3600 ∨ 0x38d0 ≤ a.toNat) → (a.toNat < 0x1610 + 16 * i ∨ 0x1620 + 16 * i ≤ a.toNat) → (a.toNat < F - 32 ∨ F ≤ a.toNat) →
      (a.toNat < F + 104 ∨ F + 128 ≤ a.toNat) → (sv = 0 ∨ a.toNat < sv + 32 * i ∨ sv + 32 * i + 32 ≤ a.toNat) → v.getMem a = t.getMem a := by
    intro a h1 h6 h2 h3 h4 h5
    rw [m2 a (by simp only [List.forall_mem_singleton]; exact h2), m1 a]
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    rcases sR with ⟨_, _, e⟩ | ⟨_, _, e⟩ <;> rw [e] <;> omega
  have hlen := I.len
  refine ⟨p2, ⟨(k _ (by decide)).trans R.r2, (k _ (by decide)).trans R.r8, (k _ (by decide)).trans R.r9, (k _ (by decide)).trans R.r18,
    (k _ (by decide)).trans R.r19, (k _ (by decide)).trans R.r20, (k _ (by decide)).trans R.r21, (k _ (by decide)).trans R.r22, x27⟩,
    by simp [hlen], ?_, (I.keep.trans r1 (fun _ h => h) (by decide)).trans r2 (fun _ h => h) (by decide), fun a ha => ?_, fun p hp => ?_, fun j hj => ?_,
    fun n h1 h2 h3 => ?_, fun h0 j hj => ?_, fun h => ?_⟩
  · rw [x24, r1 .x24 (by decide), I.hi, n1.2.2, List.map_append, List.map_singleton, ← hiMaskOf_or_append _ _ (by rw [List.length_map]; omega),
      List.length_map, hlen]
  · have ha' := ha
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha'
    rw [M a (by omega) (by omega) (by omega) (by omega) (by omega) (by rcases sR with ⟨_, e, _⟩ | ⟨_, e, _⟩ <;> rw [e] at ha' <;> omega), I.mem a ha]
  · have h104 : p.2 ≤ 96 := by revert p; decide
    rw [M _ (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES]; omega) (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES]; omega) (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES]; omega) (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES]; omega) (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES]; omega) (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES]; omega), I.saved p hp]
  · rw [getD_snoc _ _ _ _ (by omega), hlen]
    split_ifs with h
    · rw [M _ (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES]; omega) (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES]; omega) (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES]; omega) (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES]; omega) (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES]; omega) (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES]; omega),
        M _ (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES]; omega) (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES]; omega) (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES]; omega) (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES]; omega) (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES]; omega) (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES]; omega)]
      exact I.ends j h
    · obtain rfl : j = i := by omega
      exact ⟨g0.trans n1.1, g1.trans n1.2.1⟩
  · rw [M _ (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES]; omega) (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES]; omega) (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES]; omega) (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES]; omega) (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES]; omega) (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES]; omega)]
    exact I.zero n (by omega) h2 h3
  · have hlo := (hw h0).1
    rw [getD_snoc _ _ _ _ (by omega), hlen]
    split_ifs with h
    · obtain ⟨o0, o8, o16⟩ := I.opened h0 j h
      refine ⟨?_, ?_, ?_⟩ <;> rw [M _ (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES]; omega) (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES]; omega) (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES]; omega) (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES]; omega) (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES]; omega) (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES]; omega)] <;> assumption
    · obtain rfl : j = i := by omega
      exact (o1 h0).of_memEqOutside m2 (by simp only [List.forall_mem_singleton]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES]; omega) (by simp only [List.forall_mem_singleton]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES]; omega)
        (by simp only [List.forall_mem_singleton]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES]; omega)

  · have e : (((xs ++ [y]).map Prod.fst).take (foldA l)) = es := by
      rw [hes (by omega), List.map_append, List.take_append_of_le_length (by rw [List.length_map]; omega)]
    rw [e]
    exact pairKeep hl (oP (by omega)) m2 (by simp only [List.forall_mem_singleton]; omega)

#print axioms leafLoop_step

end Alias29.Images.FieldTree
