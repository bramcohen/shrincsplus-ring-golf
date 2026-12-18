import Alias29ColumnFamilyOff
import Alias29ColumnFamilyChunk
namespace Alias29.Images.FieldTree.Sr.SearchP
open ShrincsGolf OracleComp OracleSpec
open Alias29.Images.FieldTree.Sr Alias29.Images.FieldTree.Sr.Signer
open ShrincsGolfCandidate.S2795.Scheme (hQuery evalWithAnswerFn_hQuery)
open ShrincsGolfCandidate.Match
set_option maxRecDepth 4200
set_option maxHeartbeats 290000
noncomputable section
variable (h : Hash) (c : Ctx)

open Alias29.Shortage (Ans)
def rootRead (l r : Tr) (k : Nat) (p : IdPair) : Ans :=
  h (c.ask k 0 0 ((XL h c l k 0).getD p.1 0) ((XR h c r k 0).getD p.2 0))
theorem read_hf {b m s : Nat} {l r : Tr} {k : Nat} {p : IdPair}
    (e : p ∈ (hf h c b l r k 0 m s).q) :
    let st := hf h c b l r k 0 m s
    h (c.ask k 0 0 (st.l.at' p.1) (st.r.at' p.2)) = rootRead h c l r k p := by
  have u : p ∈ dt h c b l r k 0 s :=
    List.mem_of_mem_drop e
  have v := mem_dI b (XL h c l k 0) (XR h c r k 0) u
  simp only [hf,rootRead,XL,XR]
  rw [at_stP h c l (k-1) (2*0) v.2.1,at_stP h c r (k-1) (2*0+1) v.2.2.2.1]
theorem chunk_drop {α : Type} {xs ys : List α} {m : Nat} (p : xs <+: ys) (u : m ≤ xs.length) :
    ys.drop m = xs.drop m ++ ys.drop xs.length := by
  conv_lhs => rw [List.prefix_append_drop p,List.drop_append_of_le_length u]

theorem chunks {b m s : Nat} {l r : Tr} {k : Nat}
    (g : (XL h c l k 0).length + (XR h c r k 0).length = l.cap + r.cap)
    (u : s ≤ l.cap + r.cap) (le : m ≤ (dt h c b l r k 0 s).length) :
    (dA h c b l r k 0).drop m = (hf h c b l r k 0 m s).q ++
      (dA h c b l r k 0).drop (dt h c b l r k 0 s).length :=
  chunk_drop (prefix_dI b _ _ (u.trans_eq g.symm)) le
theorem hf_next (b m s : Nat) (l r : Tr) (k : Nat) :
    { hf h c b l r k 0 m s with q := [] } = hf h c b l r k 0 (dt h c b l r k 0 s).length s := by
  simp only [hf,List.drop_length]
#print axioms read_hf
end
end Alias29.Images.FieldTree.Sr.SearchP
