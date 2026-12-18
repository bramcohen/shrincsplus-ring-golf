import Alias29ColumnPending
import Alias29ColumnModelScan
namespace Alias29.Shortage.Replay
open ShrincsGolfCandidate.Match (prs)
open Alias29.Images.FieldTree.Sr Alias29.Images.FieldTree.Sr.Signer
open ShrincsGolf OracleSpec OracleComp
open scoped Classical
noncomputable section
set_option maxHeartbeats 700000
set_option maxRecDepth 7100
set_option exponentiation.threshold 10000
theorem outcome (h : Hash) (c : Ctx) (n : Nat) (tl tr : Tr) (k : Nat) :
    (evalWithAnswerFn h (searchM c (.join 19 n tl tr) k)).map (Prod.map VT.val VT.val) =
      (active h (nextM c tl (k-1) 0) (nextM c tr (k-1) 1) (tl.cap+tr.cap)
        ⟨St.init tl,St.init tr,[],[],[]⟩).or
        ((prs (agree 19) (UV h c tl (k-1) 0) (UV h c tr (k-1) 1)).head?) := by
  let b := 19
  have i0 := inv_init h c (.join b n tl tr) k 0
  have e0 : ta h c b tl tr k 0 0 = 0 := tauH_eq _ _ _ (Nat.zero_le _) (fun _ h => absurd h (Nat.not_lt_zero _)) (Nat.zero_le _)
  obtain ⟨_, _, _, _, i0⟩ := i0
  rw [e0] at i0
  obtain ⟨p1, p2⟩ := fill_spec h c (b := b) (next_spec h c tl (k - 1) (2 * 0)) (next_spec h c tr (k - 1) (2 * 0 + 1)) 0 (tl.cap + tr.cap)
    ⟨St.init tl, St.init tr, [], [], []⟩ 0 i0 (fun _ h => absurd h (Nat.not_lt_zero _)) (Nat.le_add_right _ _)

  unfold active headPair
  rw [searchM,evalWithAnswerFn_bind]
  simp only [Nat.mul_zero,Nat.zero_add] at p2
  unfold b at p2
  generalize evalWithAnswerFn h (fillM 19 (nextM c tl (k - 1) 0) (nextM c tr (k - 1) 1)
    (tl.cap + tr.cap) ⟨St.init tl, St.init tr, [], [], []⟩) = y at p2 ⊢
  obtain ⟨ok, ⟨l',r',xs',ys',q'⟩⟩ := y
  rcases p2 with ⟨_,o2,_,_,_⟩ | ⟨_,o2,f1,f2,_⟩
  · obtain ⟨p,q',rfl⟩ := List.exists_cons_of_ne_nil (show q' ≠ [] from o2)
    rfl
  · change q' = [] at o2
    subst q'
    obtain ⟨_,a2,_,_⟩ := batch_spec h c tl (k-1) 0 l' f1
    obtain ⟨_,b2,_,_⟩ := batch_spec h c tr (k-1) 1 r' f2
    simp only [evalWithAnswerFn_bind,evalWithAnswerFn_pure]
    rw [←a2,←b2,←map_pairs,List.head?_map]
    rfl
#print axioms outcome
end
end Alias29.Shortage.Replay
