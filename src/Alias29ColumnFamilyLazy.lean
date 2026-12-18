import Alias29SrRef5
namespace Alias29.Images.FieldTree.Sr.SearchP
open ShrincsGolf OracleComp OracleSpec
open Alias29.Images.FieldTree.Sr Alias29.Images.FieldTree.Sr.Signer
open ShrincsGolfCandidate.S2795.Scheme (hQuery evalWithAnswerFn_hQuery)
open ShrincsGolfCandidate.Match
set_option maxRecDepth 4200
set_option maxHeartbeats 290000
noncomputable section
variable (h : Hash) (c : Ctx)

theorem ready : ∀ {t : Tr} {k i m : Nat}, WFt t → Gd h c t k i → m ≤ t.cap →
    Ok h c t k i m ∧ ((E h c t k i).Nodup → Nf h c t k i m)
  | .tip _, _, _, _, _, _, le => by
    rw [Ok,Nf]
    exact ⟨le, fun nd => nd.take⟩
  | .join b n l r, k, i, m, wf, g, le => by
    rw [WFt] at wf
    rw [Gd] at g
    change m ≤ n at le
    have bound : ta h c b l r k i m ≤ l.cap + r.cap := by
      have z := tauH_le (agree b) (XL h c l k i) (XR h c r k i) m
      unfold XL XR at z
      rw [Gd.len h c g.1.1,Gd.len h c g.1.2] at z
      exact z
    have eq := wf.2.2.1
    have left := ready (m:=(ta h c b l r k i m + 1)/2) wf.2.2.2.1 g.1.1 (by omega)
    have right := ready (m:=ta h c b l r k i m / 2) wf.2.2.2.2 g.1.2 (by omega)
    rw [Ok,Nf]
    exact ⟨⟨le,(le.trans g.2.2.2).trans_eq (D_len h c b l r k i),left.1,right.1⟩,
      fun nd => ⟨nd.take,left.2 g.2.1,right.2 g.2.2.1⟩⟩
theorem clean_hf {b n : Nat} {l r : Tr} {k i : Nat}
    (wf : WFt (.join b n l r)) (g : Gd h c (.join b n l r) k i) (m s : Nat) :
    let st := hf h c b l r k i m s
    s ≤ l.cap + r.cap → (st.l.twins || st.r.twins) = false := by
  rw [WFt] at wf
  rw [Gd] at g
  have eq := wf.2.2.1
  intro st hs
  exact Bool.or_eq_false_iff.mpr
    ⟨(twins_iff h c _ _ _ _).mpr ((ready h c wf.2.2.2.1 g.1.1 (m:=(s+1)/2) (by omega)).2 g.2.1),
     (twins_iff h c _ _ _ _).mpr ((ready h c wf.2.2.2.2 g.1.2 (m:=s/2) (by omega)).2 g.2.2.1)⟩
#print axioms clean_hf
end
end Alias29.Images.FieldTree.Sr.SearchP
