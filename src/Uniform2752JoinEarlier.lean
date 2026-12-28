import Uniform2752JoinRoot
import Uniform2752JoinState
import Uniform2752JoinStore

/-! At transfer the blocked draw has not returned. The prefix at
CUR zero therefore consists of exactly the earlier rectangle, even
when a child will deliver more rows during batch completion. -/

namespace Uniform2752.JoinState
open Uniform2752.JoinReuse Uniform2752.JoinPairs Uniform2752.JoinCursor
open Uniform2752.JoinStore
set_option autoImplicit false

variable {X V : Type} [DecidableEq X] [Inhabited V]

private theorem early_read (f : X → V) (A B : List X) (i : Nat) (hi : i < A.length) :
    load f A B i = ((A.map f)[i]?).getD default := by
  simp [load,cells,List.getElem?_append_left hi,List.getElem?_eq_getElem hi]

theorem Frame.earlier {A B C D : List X} {f g : X → V} {ok : V → V → Bool}
    {a cap p : Nat} {out : List Pair}
    (h : Frame (atPair (A.map f) (C.map g) ok) A.length C.length cap a 0 p out)
    (lo : (a+1)/2 ≤ A.length) (hi : a/2 ≤ C.length) :
    out = JoinOffers.earlier (JoinRoot.test (load f A B) (load g C D) ok) a := by
  have streamEq := h.fresh.seen
  rw [List.append_nil] at streamEq
  rw [streamEq,stream,JoinOffers.earlier]
  apply List.flatMap_congr
  intro s hs
  have lt := List.mem_range.mp hs
  symm
  apply step_eq (by omega) (by omega) lo hi
  intro pair x y
  rw [JoinRoot.test,atPair,early_read f A B _ (x.trans_le lo),early_read g C D _ (y.trans_le hi)]

#print axioms Frame.earlier
end Uniform2752.JoinState
