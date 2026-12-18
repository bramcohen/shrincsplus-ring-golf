import Alias29TreeLeafTail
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
def slotA (i : Nat) : Nat := 0x2000 + 32 * i
def htChainOff : Nat → Nat | 0 => 46 | l + 1 => htChainOff l + htL l
def htLeafM (l tree lf : Nat) (coefs ds : List Nat) : OracleComp HashSpec (Node × List Node) := do
  let cs ← seqM (fun c => do
    let mid ← htChainM l tree lf c 0 (htW l - 1 - ds.getD c 0) (startOf coefs lf c)
    let fin ← htChainM l tree lf c (htW l - 1 - ds.getD c 0) (ds.getD c 0) mid
    pure (fin, mid)) (foldA l) 0
  let ts ← seqM (fun c => do
    let mid ← foldChainM l tree lf c (cs.map Prod.fst) 0 (htW l - 1 - ds.getD c 0) (startOf coefs lf c)
    let fin ← foldChainM l tree lf c (cs.map Prod.fst) (htW l - 1 - ds.getD c 0) (ds.getD c 0) mid
    pure (fin, mid)) 3 (foldA l)
  let ans ← hQuery (wireFoldLeaf l tree lf (ts.map Prod.fst))
  let nd ← leafFinM l tree lf ans
  pure (nd, (cs ++ ts).map Prod.snd)
/-- `ht_leaf`: all chains of one leaf and the leaf hash. With `sv ≠ 0` it also saves the values that the word `ds` opens. -/
theorem htLeaf_layout {image : Image} {E : TreeEnt} {pad : Word} (hT : TreeLayout image E pad) (hD : DoubleAt image E) (s : MachineState) (hpc : s.pc = E.ht_leaf)
    (l tree lf : Nat) (cs ds : List Nat) (cb : Word) (sv : Nat) (hl : l < 4) (route : FullRoute image E l) (hlf : lf < htN l) (hcb : CBuf cb)
    (hcs : CoefAt s cb cs) (hds : ∀ c, ds.getD c 0 < htW l) (hsv : sv = 0 ∨ sv = slotA (1 + htChainOff l) ∧ WDigs s ds (htL l))
    (hsp : StackOK s 160) (ha0 : s.getReg .x10 = BitVec.ofNat 64 l) (ha1 : s.getReg .x11 = BitVec.ofNat 64 tree)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 lf) (ha3 : s.getReg .x13 = BitVec.ofNat 64 sv) (ha4 : s.getReg .x14 = BitVec.ofNat 64 (htL l))
    (ha5 : s.getReg .x15 = BitVec.ofNat 64 (htW l - 1)) (ha6 : s.getReg .x16 = cb) :
    SimRun image s (htLeafM l tree lf cs ds) 58000 (fun t r c =>
      Ret s t callerClob [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), if sv = 0 then (0, 0) else (sv, sv + 32 * htL l), stk s 160] ∧
      NodeRegs t .x10 .x11 .x12 r.1 ∧ InLeaf l r.1 ∧ (sv ≠ 0 → ∀ c < htL l, NodeAt t (BitVec.ofNat 64 (sv + 32 * c)) (r.2.getD c 0)) ∧
      Cost c 74000 (htL l * (htW l - 1) + 1 + dblN l)) := by
  obtain ⟨hL1, hL2, hW1, hW2, hA, -⟩ := htL_bd hl
  obtain ⟨sp8, splo, sphi⟩ := hsp
  have hN := htN_bd hl
  have hso : htChainOff l + htL l ≤ 132 := by rcases layer_cases hl with rfl | rfl | rfl | rfl <;> decide
  obtain ⟨F, hF⟩ : ∃ F, (s.getReg .x2).toNat = F + 128 := ⟨(s.getReg .x2).toNat - 128, by omega⟩
  have hx2 : s.getReg .x2 = BitVec.ofNat 64 (F + 128) := by rw [← hF, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hmb : MEMORY_BYTES = 16777216 := rfl
  rw [hF] at sp8 splo sphi
  have hsv8 : sv % 8 = 0 := by rcases hsv with rfl | ⟨rfl, _⟩ <;> (try simp only [slotA]) <;> omega
  have hsvh : sv + 704 ≤ 0x3600 := by rcases hsv with rfl | ⟨rfl, _⟩ <;> (try simp only [slotA]) <;> omega
  have hw : sv ≠ 0 → 0x2000 ≤ sv ∧ WDigs s ds (htL l) := by
    rcases hsv with rfl | ⟨rfl, h⟩
    · exact fun h => absurd rfl h
    · exact fun _ => ⟨by simp only [slotA]; omega, h⟩
  obtain ⟨t, a1, p1, r1, m1, R1, x24, S1, z1⟩ := lfP_spec hT s hpc hx2 (by omega) (by omega) sphi ha0 ha1 ha2 ha3 ha4 ha5 ha6
  have I0 : LeafInv E F l tree lf sv cb s 0 [] t := by
    refine ⟨by rw [p1, if_pos (by omega)], R1, rfl, x24, r1, m1.mono fun a ha => ?_, S1, fun _ h => absurd h (by omega), fun n h1 h2 h3 => z1 n (by omega) h2 h3,
      fun _ _ h => absurd h (by omega), fun h => absurd h (by omega)⟩
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha ⊢
    omega
  -- one round, for any chain
  have step := leafLoop_step (F := F) (l := l) (tree := tree) (lf := lf) (sv := sv) (cb := cb) hT route cs ds s hl (by omega) (by omega) (by omega) sphi hsv8 hsvh hcb hcs hds hw
  -- the ordinary chains
  let f1 : Nat → OracleComp HashSpec (Node × Node) := fun c => do
    let mid ← htChainM l tree lf c 0 (htW l - 1 - ds.getD c 0) (startOf cs lf c)
    let fin ← htChainM l tree lf c (htW l - 1 - ds.getD c 0) (ds.getD c 0) mid
    pure (fin, mid)
  let f2 : List Node → Nat → OracleComp HashSpec (Node × Node) := fun es c => do
    let mid ← foldChainM l tree lf c es 0 (htW l - 1 - ds.getD c 0) (startOf cs lf c)
    let fin ← foldChainM l tree lf c es (htW l - 1 - ds.getD c 0) (ds.getD c 0) mid
    pure (fin, mid)
  have e1 : ∀ c < foldA l, f1 c = oneChainM l tree lf cs ds [] c := fun c hc => by simp only [f1, oneChainM, runM, if_pos hc]
  have e2 : ∀ es c, foldA l ≤ c → f2 es c = oneChainM l tree lf cs ds es c := fun es c hc => by simp only [f2, oneChainM, runM, if_neg (Nat.not_lt.2 hc)]
  have loop1 := seqM_run (image := image) (f := f1) (I := LeafInv E F l tree lf sv cb s) (n := foldA l) (m := 1480 + 2 * 33 + 19 * (htW l - 1))
    (K := 2080 + 2 * 33 + 21 * (htW l - 1)) (B := htW l - 1)
    (fun i xs t hi I => by rw [e1 i hi]; exact step i xs t (by omega) I [] (fun h => absurd h (by omega)) (Or.inl ⟨hi, rfl, rfl, rfl⟩)) (foldA l) 0 [] t (by omega) I0
  -- the absorbing chains
  have e : htLeafM l tree lf cs ds = seqM f1 (foldA l) 0 >>= fun xs => seqM (f2 (xs.map Prod.fst)) 3 (foldA l) >>= fun ys =>
      hQuery (wireFoldLeaf l tree lf (ys.map Prod.fst)) >>= fun ans => leafFinM l tree lf ans >>= fun nd => pure (nd, (xs ++ ys).map Prod.snd) := rfl
  have num : foldA l * (1480 + 2 * 33 + 19 * (htW l - 1)) + (1480 + 2 * 221 + 23 * (htW l - 1) + 2 * (1480 + 2 * 45 + 23 * (htW l - 1))) ≤ 57700 ∧
      foldA l * (2080 + 2 * 33 + 21 * (htW l - 1)) + (2080 + 2 * 221 + 25 * (htW l - 1) + 2 * (2080 + 2 * 45 + 25 * (htW l - 1))) ≤ 73700 ∧
      foldA l * (htW l - 1) + (2 + 1) * (htW l - 1) = htL l * (htW l - 1) := by rcases layer_cases hl with rfl | rfl | rfl | rfl <;> decide
  obtain ⟨num1, num2, num3⟩ := num
  rw [e]
  refine steps_run (m := foldA l * (1480 + 2 * 33 + 19 * (htW l - 1)) + ((1480 + 2 * 221 + 23 * (htW l - 1) + 2 * (1480 + 2 * 45 + 23 * (htW l - 1))) + 84)) a1 ?_ (by omega)
  refine SimRun.bind_flat loop1 ?_
  rintro t1 ws c1 ⟨I1, hc1⟩ _
  rw [List.nil_append] at I1
  have hes : (ws.map Prod.fst).take (foldA l) = ws.map Prod.fst := List.take_of_length_le (by rw [List.length_map, I1.len])
  have step2 : ∀ {r a b : Nat} i xs t, i < htL l → LeafInv E F l tree lf sv cb s i xs t ∧ foldA l ≤ i ∧ (xs.map Prod.fst).take (foldA l) = ws.map Prod.fst → Rt l i r a b →
      SimRun image t (f2 (ws.map Prod.fst) i) (1480 + 2 * r + a * (htW l - 1)) (fun u y c =>
        (LeafInv E F l tree lf sv cb s (i + 1) (xs ++ [y]) u ∧ foldA l ≤ i + 1 ∧ ((xs ++ [y]).map Prod.fst).take (foldA l) = ws.map Prod.fst) ∧
        Cost c (2080 + 2 * r + b * (htW l - 1)) (htW l - 1)) := fun i xs t hi ⟨I, h1, h2⟩ hR => by
    rw [e2 _ i h1]
    refine (step i xs t hi I _ (fun _ => h2.symm) hR).conseq le_rfl ?_
    rintro u y c ⟨J, hc⟩ _
    exact ⟨⟨J, by omega, by rw [List.map_append, List.take_append_of_le_length (by rw [List.length_map, I.len]; exact h1), h2]⟩, hc⟩
  have loop2 := seqM_run_first (image := image) (f := f2 (ws.map Prod.fst)) (n := htL l)
    (I := fun i xs t => foldA l < i ∧ LeafInv E F l tree lf sv cb s i xs t ∧ foldA l ≤ i ∧ (xs.map Prod.fst).take (foldA l) = ws.map Prod.fst)
    (m := 1480 + 2 * 45 + 23 * (htW l - 1)) (K := 2080 + 2 * 45 + 25 * (htW l - 1)) (B := htW l - 1) (m0 := 1480 + 2 * 221 + 23 * (htW l - 1)) (K0 := 2080 + 2 * 221 + 25 * (htW l - 1))
    (fun i xs t hi ⟨h0, I⟩ => (step2 i xs t hi I (Or.inr (Or.inr ⟨h0, rfl, rfl, rfl⟩))).conseq le_rfl (by rintro u y c ⟨J, hc⟩ _; exact ⟨⟨by omega, J⟩, hc⟩)) 2 (foldA l) ws t1 (by omega)
    ((step2 (foldA l) ws t1 (by omega) ⟨I1, le_rfl, hes⟩ (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))).conseq le_rfl (by rintro u y c ⟨J, hc⟩ _; exact ⟨⟨by omega, J⟩, hc⟩))
  refine SimRun.bind_flat loop2 ?_
  rintro u ys c ⟨⟨-, I, -, -⟩, hc⟩ _
  have hys : (ws ++ ys).drop (foldA l) = ys := by rw [← I1.len, List.drop_left]
  have tail := (leafTail_spec hT hD s hl (by omega) (by omega) (by omega) sphi hsvh (fun h => (hw h).1) hx2 (ws ++ ys) u I).map
    (fun nd => (nd, (ws ++ ys).map Prod.snd))
  rw [map_eq_bind_pure_comp, bind_assoc, hys] at tail
  refine tail.conseq le_rfl ?_
  rintro v r c2 ⟨nd, ⟨q1, q2, q3, q4, qi, q5, q6⟩, rfl⟩ _
  refine ⟨⟨q1, q2, q3.mono fun a ha => ?_⟩, q4, qi, fun h0 c hc => ?_, ?_⟩
  · simp only [stk, hF, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha ⊢
    refine ⟨ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1, by have := ha.2.2.2.2; omega⟩
  · have e : ((ws ++ ys).map Prod.snd).getD c 0 = ((ws ++ ys).getD c 0).2 := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
      cases (ws ++ ys)[c]? <;> rfl
    rw [e]; exact q5 h0 c hc
  · exact cost_mono (cost_add (cost_steps _ _) (cost_add hc1 (cost_add hc q6))) (by omega) (by omega)

#print axioms htLeaf_layout

end Alias29.Images.FieldTree
