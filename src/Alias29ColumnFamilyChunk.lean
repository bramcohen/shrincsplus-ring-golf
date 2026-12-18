import Alias29ColumnFamilyLazy
namespace Alias29.Images.FieldTree.Sr.SearchP
open ShrincsGolf OracleComp OracleSpec
open Alias29.Images.FieldTree.Sr Alias29.Images.FieldTree.Sr.Signer
open ShrincsGolfCandidate.S2795.Scheme (hQuery evalWithAnswerFn_hQuery)
open ShrincsGolfCandidate.Match
set_option maxRecDepth 4200
set_option maxHeartbeats 290000
noncomputable section
variable (h : Hash) (c : Ctx)

theorem next_chunk {b n : Nat} {l r : Tr} {k : Nat}
    (wf : WFt (.join b n l r)) (g : Gd h c (.join b n l r) k 0)
    {m s : Nat} (hs : s ≤ l.cap + r.cap) (hm : (dt h c b l r k 0 s).length = m) (lt : m < n) :
    ∃ t, s < t ∧ t ≤ l.cap + r.cap ∧ m < (dt h c b l r k 0 t).length ∧
      evalWithAnswerFn h (fillP b (nextP c l (k-1) 0) (nextP c r (k-1) 1)
        (l.cap + r.cap) (hf h c b l r k 0 m s)) = (true,hf h c b l r k 0 m t) := by
  have key := (ready h c (m:=m+1) wf g (show m+1 ≤ n from lt)).1
  rw [Ok] at key
  rw [WFt] at wf
  rw [Gd] at g
  have eq := wf.2.2.1
  have a := (ready h c (m:=(s+1)/2) wf.2.2.2.1 g.1.1 (by omega)).1
  have d := (ready h c (m:=s/2) wf.2.2.2.2 g.1.2 (by omega)).1
  have f := (fillP_spec h c (b:=b) (i:=0) (k:=k) (nextP_spec h c l (k-1) 0)
    (nextP_spec h c r (k-1) 1) m (l.cap + r.cap) s a d (fun u hu =>
      (prefix_dI b _ _ hu.le).length_le.trans_eq hm) hm.ge (by omega)).2
  rcases f with ⟨t,e,ol,orr,more,_⟩ | bad
  · have order : s < t := by
      by_contra! ne
      have u : (dt h c b l r k 0 t).length ≤ (dt h c b l r k 0 s).length :=
        (prefix_dI b _ _ ne).length_le
      omega
    have left := (Ok.le h c ol).trans (E_len h c _ _ _)
    have right := (Ok.le h c orr).trans (E_len h c _ _ _)
    exact ⟨t,order,by omega,more,e⟩
  · exact (bad.2.2.2.2.2.2 key.2).elim
#print axioms next_chunk
end
end Alias29.Images.FieldTree.Sr.SearchP
