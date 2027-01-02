import Uniform2752NonceBuilderWalk
import Uniform2752NonceUndo
import Uniform2752ReaderEndpoints

/-! Final mark of the canonical leaf, as in ReaderCanonicalLeafEndpoints2752.md. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.TopReplay
open ShrincsGolf OracleComp
open ShrincsGolfCandidate.S2795.Scheme (evalWithAnswerFn_hQuery)
open _root_.Alias29.Images.FieldTree (Node HI_A chainNodeOf startOf)
open _root_.Alias29.Images.Tree (htN)
open _root_.Alias29.Shortage (Ans)
open _root_.Alias29.U2754.Images (RawTable)
open _root_.Uniform2752.Reader.Program (queryList)
open _root_.Uniform2752.Reader.PlaceLayers
open _root_.Uniform2752.Reader.PM.UpperWalk (feedAt fedMixed)
open _root_.Uniform2752.Reuse.Mask.LogRows (leaves stop endpoint project tau)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3600000

private theorem chainCons (x : Hash) (l t f c : ℕ) (es : List Node)
    (st n : ℕ) (X : Node) :
    evalWithAnswerFn x (chainL l t f c es st (n+1) X) =
      X :: evalWithAnswerFn x
        (chainL l t f c es (st+1) n (chainNodeOf (x (stepL l t f c st es X)))) := by
  simp only [chainL, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure]

private theorem chainLast (r : RawTable) (H : Hash) {l t f c : ℕ} (es : List Node)
    (hl : l < 4) (ht : t < treesL l) (hf : f < htN l) (hc : c < chainsL l)
    (n st : ℕ) (X fallback : Node) (count : st+(n+1) = widthL l c-1)
    (listed : Listed (mixed r H) (chainL l t f c es st (n+1) X)) :
    (evalWithAnswerFn (mixed r H) (chainL l t f c es st (n+1) X)).getLastD fallback =
      chainNodeOf (feedAt r H (idxL l t f c (widthL l c-2))) := by
  induction n generalizing st X fallback with
  | zero =>
      let q := stepL l t f c st es X
      rw [chainL] at listed
      have mem : q ∈ queryList (mixed r H) (allTrees 0) :=
        listed.parts.1 q (by change q ∈ [q]; simp)
      have hs : st+1 < widthL l c := by omega
      have answer := fedMixed r H q mem _ (cls_step l t f c st es X hl ht hf hc hs)
      rw [chainCons]
      change chainNodeOf (mixed r H q) = _
      rw [answer, show st = widthL l c-2 by omega]
  | succ n ih =>
      rw [chainL] at listed
      have next : Listed (mixed r H) (chainL l t f c es (st+1) (n+1)
          (chainNodeOf (mixed r H (stepL l t f c st es X)))) :=
        listed.parts.2.parts.1
      rw [chainCons, List.getLastD_cons]
      exact ih (st+1) _ X (by omega) next

private theorem columnsLast (r : RawTable) (H : Hash) {l t f c : ℕ} (co : List ℕ)
    (hl : l < 4) (ht : t < treesL l) (hf : f < htN l) (hc : c < chainsL l)
    (k d : ℕ) (es : List Node) (lo : d ≤ c) (hi : c < d+k)
    (listed : Listed (mixed r H) (chainsLs l t f co k d es)) :
    ((evalWithAnswerFn (mixed r H) (chainsLs l t f co k d es)).getD (c-d) []).getLastD 0 =
      chainNodeOf (feedAt r H (idxL l t f c (widthL l c-2))) := by
  induction k generalizing d es with
  | zero => omega
  | succ k ih =>
      let x := mixed r H
      let chain := chainL l t f d es 0 (widthL l d-1) (startOf co f d)
      let m := evalWithAnswerFn x chain
      let tail := chainsLs l t f co k (d+1) (es ++ [m.getLastD 0])
      have step : evalWithAnswerFn x (chainsLs l t f co (k+1) d es) =
          m :: evalWithAnswerFn x tail := by
        simp only [chainsLs, evalWithAnswerFn_bind, evalWithAnswerFn_pure, chain, m, tail]
      change ((evalWithAnswerFn x (chainsLs l t f co (k+1) d es)).getD (c-d) []).getLastD 0 = _
      rw [step]
      rw [chainsLs] at listed
      by_cases atHead : c = d
      · subst d
        rw [Nat.sub_self, List.getD_cons_zero]
        have positive : 1 < widthL l c := by unfold widthL; split_ifs <;> omega
        have count : widthL l c-1 = (widthL l c-2)+1 := by omega
        change (evalWithAnswerFn x
          (chainL l t f c es 0 (widthL l c-1) (startOf co f c))).getLastD 0 = _
        have first : Listed x (chainL l t f c es 0 (widthL l c-1) (startOf co f c)) :=
          listed.parts.1
        rw [count] at first ⊢
        exact chainLast r H es hl ht hf hc (widthL l c-2) 0 _ 0 (by omega) first
      · rw [show c-d = (c-(d+1))+1 by omega, List.getD_cons_succ]
        exact ih (d+1) (es ++ [m.getLastD 0]) (by omega) (by omega) listed.parts.2.parts.1

theorem chainNodeOf_project (z : Ans) : (chainNodeOf z).toNat = (project z).val := by
  have small := (project z).isLt
  change z.toNat % 2^121 + 2^121 * (z.toNat / 2^128 % 2^64 % 131) < 131 * 2^121 at small
  unfold chainNodeOf
  simp only [BitVec.toNat_ofNat, BitVec.toNat_extractLsb', Nat.pow_zero, Nat.div_one, HI_A]
  change (z.toNat % 2^121 + (z.toNat / 2^128 % 2^64 % 131) * 2^121) % 2^129 =
    z.toNat % 2^121 + 2^121 * (z.toNat / 2^128 % 2^64 % 131)
  rw [Nat.mul_comm (z.toNat / 2^128 % 2^64 % 131) (2^121)]
  exact Nat.mod_eq_of_lt (small.trans (by decide))

theorem canonicalLeafEndpoint {D : Finset Query} (hb : _root_.Alias29.U2754.Images.Bank.book ⊆ D)
    (r : RawTable) (H : Hash) (Y : D → Ans)
    (l t : ℕ) (hl : l < 4) (ht : t < treesL l)
    (i : Fin (leaves l)) (j : Fin 3)
    (word : Y (endpoint hb l t i j) = feedAt r H (idxL l t i.val (18+l%2+j.val) (stop l))) :
    let x := mixed r H
    let m := evalWithAnswerFn x (leafL l t i.val (refCo x l t i.val))
    ((m.getD (18+l%2+j.val) []).getLastD 0).toNat = (tau hb l t Y i j).val := by
  intro x m
  let c := 18+l%2+j.val
  have hf : i.val < htN l := by
    rcases (show l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 by omega) with rfl|rfl|rfl|rfl <;> exact i.isLt
  have hj := j.isLt
  have hc : c < chainsL l ∧ widthL l c-2 = stop l := by
    rcases (show l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 by omega) with rfl|rfl|rfl|rfl <;>
      simp [c, chainsL, plainL, widthL, stop] <;> omega
  have last := columnsLast r H (refCo x l t i.val) hl ht hf hc.1 (chainsL l) 0 []
    (Nat.zero_le c) (by simpa only [Nat.zero_add] using hc.1) (leafListed x hl ht hf)
  change ((m.getD c []).getLastD 0).toNat = (project (Y (endpoint hb l t i j))).val
  have endMark : (m.getD c []).getLastD 0 =
      chainNodeOf (feedAt r H (idxL l t i.val c (widthL l c-2))) := last
  rw [endMark, hc.2, word, chainNodeOf_project]

#print axioms chainNodeOf_project
#print axioms canonicalLeafEndpoint
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.TopReplay
