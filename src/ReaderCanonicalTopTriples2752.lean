import ReaderCanonicalLeafEndpoints2752
import Uniform2752NoncePaidBase

/-! Canonical HT3 inputs and first carry, as in ReaderCanonicalTopTriples2752.md. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.TopReplay
open ShrincsGolf OracleComp ShrincsGolf.Riscv RiscvZkvm.Rv64
open _root_.Alias29.Images.FieldTree (Node)
open _root_.Alias29.Shortage (Ans)
open _root_.Alias29.U2754.Images (RawTable)
open _root_.Alias29.U2752 (legacy2752)
open _root_.Alias29.U2752.Top.Mem.SignerHeap (inputLeaves)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (Paid Launch)
open _root_.Uniform2752.Reader.PlaceLayers (walkL refreshL leafL layerLeaves idxL)
open _root_.Uniform2752.Reader.PM.UpperWalk (feedAt)
open _root_.Uniform2752.Reader.PaidCylinder (paidBase paidBase_covers)
open _root_.Uniform2752.Reuse.Mask.LogRows (leaves stop endpoint tau scanInput rec3 J_HT3 Opp)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3500000

private theorem walkCons (x : Hash) (l t k i : ℕ) (co : List ℕ) :
    let fresh := evalWithAnswerFn x (refreshL 0 l t i co)
    evalWithAnswerFn x (walkL 0 l t (k+1) i co) =
      evalWithAnswerFn x (leafL l t i fresh) :: evalWithAnswerFn x (walkL 0 l t k (i+1) fresh) := by
  simp only [walkL, evalWithAnswerFn_bind, evalWithAnswerFn_pure]

private theorem walkLength (x : Hash) (l t k i : ℕ) (co : List ℕ) :
    (evalWithAnswerFn x (walkL 0 l t k i co)).length = k := by
  induction k generalizing i co with
  | zero => simp only [walkL, evalWithAnswerFn_pure, List.length_nil]
  | succ k ih => rw [walkCons, List.length_cons, ih]

private theorem walkEntry (x : Hash) (l t k i j : ℕ) (co : List ℕ) (hj : j < k)
    (incoming : i % 12 ≠ 0 → co = refCo x l t i) :
    (evalWithAnswerFn x (walkL 0 l t k i co)).getD j [] =
      evalWithAnswerFn x (leafL l t (i+j) (refCo x l t (i+j))) := by
  induction k generalizing i j co with
  | zero => omega
  | succ k ih =>
      have fresh : evalWithAnswerFn x (refreshL 0 l t i co) = refCo x l t i := by
        unfold refreshL
        split
        · rfl
        · rw [evalWithAnswerFn_pure]
          exact incoming (by assumption)
      rw [walkCons, fresh]
      cases j with
      | zero => rw [List.getD_cons_zero, Nat.add_zero]
      | succ j =>
          rw [List.getD_cons_succ, show i+(j+1) = (i+1)+j by omega]
          apply ih (i+1) j (refCo x l t i) (by omega)
          intro off
          unfold refCo
          rw [show (i+1)/12 = i/12 by omega]

private theorem mapEndpoint (row : List (List Node)) (i : ℕ) :
    (row.map (fun xs => xs.getLastD 0)).getD i 0 = (row.getD i []).getLastD 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases row[i]? <;> rfl

theorem canonicalTopInput {D : Finset Query} (hb : _root_.Alias29.U2754.Images.Bank.book ⊆ D)
    (r : RawTable) (H : Hash) (Y : D → Ans) {h : Hash} {sk : SecretKey}
    (evaluated : evalWithAnswerFn h (_root_.Alias29.U2752.Top.leaves sk) =
      evalWithAnswerFn (mixed r H) (layerLeaves 0 3 0))
    (word : ∀ (i : Fin (leaves 3)) (j : Fin 3),
      Y (endpoint hb 3 0 i j) = feedAt r H (idxL 3 0 i.val (19+j.val) (stop 3))) :
    inputLeaves h sk = scanInput (tau hb 3 0 Y) := by
  let x := mixed r H
  let rows := evalWithAnswerFn x (layerLeaves 0 3 0)
  have size : rows.length = 412 := walkLength x 3 0 412 0 []
  rw [inputLeaves, evaluated, _root_.Alias29.U2752.Top.triples, scanInput]
  change rows.map _root_.Alias29.U2752.Top.triple = _
  apply List.ext_getElem
  · simpa only [List.length_map, size, List.length_ofFn] using (show 412 = leaves 3 from rfl)
  · intro k hk _
    have bound : k < 412 := by simpa only [List.length_map, size] using hk
    let i : Fin (leaves 3) := ⟨k,bound⟩
    let row := evalWithAnswerFn x (leafL 3 0 k (refCo x 3 0 k))
    have entry : rows[k]'(size.symm ▸ bound) = row := by
      have h := walkEntry x 3 0 412 0 k [] bound (by simp)
      change rows.getD k [] = row at h
      rwa [List.getD_eq_getElem _ _ (size.symm ▸ bound)] at h
    simp only [List.getElem_map, List.getElem_ofFn]
    rw [entry]
    have tri (j : Fin 3) :
        (row.getD (19+j.val) []).getLastD 0 = BitVec.ofNat 129 (tau hb 3 0 Y i j).val := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ((tau hb 3 0 Y i j).isLt.trans (by decide))]
      exact canonicalLeafEndpoint hb r H Y 3 0 (by decide) (by decide) i j (word i j)
    unfold _root_.Alias29.U2752.Top.triple _root_.Alias29.U2752.Top.endpoints
    simp only [mapEndpoint]
    exact Prod.ext (tri 0) (Prod.ext (tri 1) (tri 2))

theorem canonicalFirstCarry {D : Finset Query} (hb : _root_.Alias29.U2754.Images.Bank.book ⊆ D)
    (input : ShrincsGolf.Input legacy2752.sizes .sign) (r : RawTable) (H : Hash) (Y : D → Ans)
    {A : Paid} {d w : MachineState} (launch : Launch A d w)
    (evaluated : evalWithAnswerFn A.h (_root_.Alias29.U2752.Top.leaves A.sk) =
      evalWithAnswerFn (mixed r H) (layerLeaves 0 3 0))
    (word : ∀ (i : Fin (leaves 3)) (j : Fin 3),
      Y (endpoint hb 3 0 i j) = feedAt r H (idxL 3 0 i.val (19+j.val) (stop 3)))
    (block : ∀ j : J_HT3 D, Y j.val = A.h j.val.val) :
    ∃ o : Opp 3, rec3 hb (paidBase hb input) Y = some o ∧
      (w.getMem 0x18f0).toNat = (o A.p.2.2.2).val % 55304 :=
  paidBase_covers hb input (tau hb 3 0 Y) launch
    (canonicalTopInput hb r H Y evaluated word) (fun j => Y j.val) (fun j _ => block j)

#print axioms canonicalTopInput
#print axioms canonicalFirstCarry
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.TopReplay
