import Alias29TreeSparsePath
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
section
variable {F lf : Nat} {s : MachineState} {cb : Word} (cs : List Nat) (hlf : lf < htN 3) (f8 : F%8 = 0)
    (hlo : 0xfcfb00 ≤ F) (hi : F+128 ≤ 2^24) (hcb : CBuf cb) (hcs : CoefAt s cb cs)
include hlf f8 hlo hi hcb hcs

theorem lowLoop (t : MachineState) (I0 : Cached F lf cb s 0 [] t) :
    SimRun Sign.image t (seqM (lowSave lf cs) (foldA 3) 0) (foldA 3*2655) (fun u ws c =>
      Cached F lf cb s (foldA 3) ws u ∧ Cost c (foldA 3*3285) (foldA 3*42) ∧ ∀ x ∈ ws, validHist x) := by
  have step := cached_step (F := F) cs s hlf f8 hlo hi hcb hcs
  have loop1 := seqM_run (image := Sign.image) (f := lowSave lf cs) (I := Cached F lf cb s)
    (n := foldA 3) (m := 2655) (K := 3285) (B := 42)
    (fun i xs t hi I => by
      have r := step i xs t (lt_trans hi (by decide)) I [] (fun h => absurd h (by omega)) (Or.inl ⟨hi,rfl,rfl,rfl⟩)
      have e : runM 3 0 lf i [] = htChainM 3 0 lf i := by funext j n x; simp [runM,hi]
      rw [e] at r; exact r) (foldA 3) 0 [] t rfl I0
  have check : ∀ i, PathInv validHist (lowSave lf cs i) := fun i =>
    save_in (htChainM 3 0 lf i) (fun j n => htChain_in 3 0 lf i n j) (startOf cs lf i) (start_in cs lf i)
  refine (validLoop loop1 check).conseq le_rfl ?_
  rintro u ws c ⟨⟨I,hc⟩,h⟩ _
  exact ⟨by rwa [List.nil_append] at I,hc,h⟩

theorem highLoop (t1 : MachineState) (ws : Hist) (I1 : Cached F lf cb s (foldA 3) ws t1) :
    SimRun Sign.image t1 (seqM (highSave lf cs (ws.map Prod.fst)) 3 (foldA 3)) (1575+6*221+25*42 + 2*(1575+6*45+25*42))
      (fun u ys c => Cached F lf cb s (htL 3) (ws ++ ys) u ∧ Cost c (2205+6*221+25*42 + 2*(2205+6*45+25*42)) (3*42) ∧
        ∀ x ∈ ys, validHist x) := by
  have step := cached_step (F := F) cs s hlf f8 hlo hi hcb hcs
  have hes : (ws.map Prod.fst).take (foldA 3) = ws.map Prod.fst := List.take_of_length_le (by rw [List.length_map,I1.len])
  let J := fun i xs t => Cached F lf cb s i xs t ∧ foldA 3 ≤ i ∧ (xs.map Prod.fst).take (foldA 3) = ws.map Prod.fst
  have step2 : ∀ {r a b : Nat} i xs t, i < htL 3 → J i xs t → Rt 3 i r a b →
      SimRun Sign.image t (highSave lf cs (ws.map Prod.fst) i) (1575+6*r+b*42) (fun u y c =>
        (foldA 3 < i+1 ∧ J (i+1) (xs ++ [y]) u) ∧ Cost c (2205+6*r+b*42) 42) := by
    rintro r a b i xs t hi ⟨I,h1,h2⟩ hR
    have r' := step i xs t hi I (ws.map Prod.fst) (fun _ => h2.symm) hR
    have e : runM 3 0 lf i (ws.map Prod.fst) = foldChainM 3 0 lf i (ws.map Prod.fst) := by
      funext j n x; simp [runM,Nat.not_lt.mpr h1]
    rw [e] at r'
    refine r'.conseq le_rfl ?_
    rintro u y c ⟨L,hc⟩ _
    exact ⟨⟨by omega,L,by omega,by rw [List.map_append,List.take_append_of_le_length (by rw [List.length_map,I.len]; exact h1),h2]⟩,hc⟩
  have loop2 := seqM_run_first (image := Sign.image) (f := highSave lf cs (ws.map Prod.fst)) (n := htL 3)
    (I := fun i xs t => foldA 3 < i ∧ J i xs t)
    (m := 1575+6*45+25*42) (K := 2205+6*45+25*42) (B := 42) (m0 := 1575+6*221+25*42) (K0 := 2205+6*221+25*42)
    (fun i xs t hi ⟨h0,I⟩ => step2 i xs t hi I (Or.inr (Or.inr ⟨h0,rfl,rfl,rfl⟩))) 2 (foldA 3) ws t1 rfl
    (step2 (foldA 3) ws t1 (by decide) ⟨I1,le_rfl,hes⟩ (Or.inr (Or.inl ⟨rfl,rfl,rfl,rfl⟩)))
  have check : ∀ i, PathInv validHist (highSave lf cs (ws.map Prod.fst) i) := fun i =>
    save_in (foldChainM 3 0 lf i (ws.map Prod.fst)) (fun j n => foldChain_in 3 0 lf i (ws.map Prod.fst) n j)
      (startOf cs lf i) (start_in cs lf i)
  refine (validLoop loop2 check).conseq le_rfl ?_
  rintro u ys c ⟨⟨⟨_,I,_,_⟩,hc⟩,h⟩ _
  exact ⟨I,hc,h⟩
end

#print axioms highLoop

end Alias29.Images.FieldTree
