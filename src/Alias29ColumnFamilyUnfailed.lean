import Alias29ColumnFamilyAdvance
import Alias29ColumnFamilyGd
namespace Alias29.Images.FieldTree.Sr.SearchP
open ShrincsGolf OracleComp OracleSpec
open Alias29.Images.FieldTree.Sr Alias29.Images.FieldTree.Sr.Signer
open ShrincsGolfCandidate.S2795.Scheme (hQuery evalWithAnswerFn_hQuery)
open ShrincsGolfCandidate.Match
noncomputable section
set_option maxHeartbeats 290000
set_option maxRecDepth 4200
section
variable (h : Hash) (c : Ctx)

variable {n b k : Nat} {l r : Tr} (A : Judge)
variable (wf : WFt (.join b n l r)) (g : Gd h c (.join b n l r) k 0)
include wf g in
theorem tryReady (fuel m s j : Nat) (hfuel : l.cap + r.cap < fuel + s) (hs : s ≤ l.cap + r.cap)
    (hm : (dt h c b l r k 0 s).length = m)
    (hit : continues A (rootRead h c l r k) ((dA h c b l r k 0).drop m) (n-m) j) :
    evalWithAnswerFn h (tryP c A b l r k fuel (n-m) j (hf h c b l r k 0 m s)) ≠ none := by
  induction fuel generalizing m s j with
  | zero => omega
  | succ f ih =>
    have lt := (room hit).1
    obtain ⟨t,st,ut,more,next⟩ := next_chunk h c wf g hs hm (by omega)
    have size : (XL h c l k 0).length + (XR h c r k 0).length = l.cap + r.cap := by
      rw [Gd] at g
      exact congrArg₂ Nat.add (Gd.len h c g.1.1) (Gd.len h c g.1.2)
    rw [chunks h c size ut more.le] at hit
    have good := off_success h c A k (hf h c b l r k 0 m t).l (hf h c b l r k 0 m t).r
      (rootRead h c l r k) _ _ _ _ (fun _ u => read_hf h c u) hit
    rw [tryP,evalWithAnswerFn_bind,next]
    simp only [ite_true,evalWithAnswerFn_bind]
    rcases good with ⟨pair,z⟩|⟨j',z,hit'⟩
    · rw [z]
      simp only [clean_hf h c wf g m t ut,Bool.false_eq_true,if_false,evalWithAnswerFn_pure]
      exact Option.some_ne_none _
    · rw [z]
      have e : n - m - (hf h c b l r k 0 m t).q.length = n - (dt h c b l r k 0 t).length := by
        simp only [hf,List.length_drop];omega
      rw [e] at hit'
      simp only [e,hf_next]
      exact ih _ t j' (by omega) ut rfl hit'
include wf g in
theorem found (hit : continues A (rootRead h c l r k) (dA h c b l r k 0) n SKIP_K) :
    evalWithAnswerFn h (fullUP c A (.join b n l r) k) ≠ none := by
  have z : dt h c b l r k 0 0 = [] := rfl
  have x := tryReady h c A wf g (l.cap+r.cap+1) 0 0 SKIP_K (by omega) (by omega)
    (by rw [z];rfl) (by rw [List.drop_zero,Nat.sub_zero]; exact hit)
  simp only [hf,Nat.reduceAdd,Nat.reduceDiv,stP_init,z,List.drop_zero,Nat.sub_zero] at x
  rw [fullUP]
  exact x
#print axioms found
end

variable (h : Hash) (c : Ctx)

open Alias29.Shortage (Ans rsd)
open Alias29.SearchCost
theorem unfailed {b n : Nat} {l r : Tr} {k : Nat}
    (A : Judge) (G B : Ans → Bool)
    (a : ∀ u, A.ok u = true ↔ G u = true)
    (u : ∀ v, A.bad v = true ↔ B v = true ∧ G v ≠ true)
    (wf : WFt (.join b n l r))
    (good : Goodn Alias29.Shortage.merkleNodeOf rsd (shp (.join b n l r))
      (orcT h c (.join b n l r) k 0).1)
    (hit : lost G B (orcT h c (.join b n l r) k 0).2
      (lst Alias29.Shortage.merkleNodeOf rsd (shp (.join b n l r)) (orcT h c (.join b n l r) k 0).1)
      14 = false) :
    evalWithAnswerFn h (fullUP c A (.join b n l r) k) ≠ none := by
  apply found h c A wf (valid_all h c _ _ _ good)
  unfold continues
  rw [lost_map (vp (XL h c l k 0) (XR h c r k 0)) (rootRead h c l r k) (fun p => h (c.ask k 0 0 p.1 p.2))
    A G B a u (fun _ => rfl), List.map_take,←D_eq,D,E_eq h c l,E_eq h c r,agree_eq,sameNode]
  exact hit
#print axioms unfailed
end
end Alias29.Images.FieldTree.Sr.SearchP
