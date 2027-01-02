# Match each actual coefficient group to the reference

W21.147 follows NonceBuilder2752 on 1ef7780de. At a physical
layer b use l = LowerLeaf.layer b and g = f/12. The goal is

~~~lean
theorem physicalCoefficients {r : RawTable} {sk : SecretKey} {h H : Hash}
    {b : Layer} {t : Word} {f : ℕ} (co : CoeffAt sk r h)
    (ht : t.toNat < treesL (LowerLeaf.layer b)) (hf : f < leaves b) :
    coefsOf (LowerLeaf.digits b (f/12))
      (joinAns (LowerLeaf.replies h b (seed128 sk) t (f/12))) =
    refCo (mixed r H) (LowerLeaf.layer b) t.toNat f
~~~

By cases on b the group count agrees with nGrps, the call count
with grpCalls and digits with grpCoefs, including the final group.
Use groupedLeaf for the group bound. For each call construct the
address using UpperWalk.treeBound. Apply co at this address. At the
same address with seed zero, cls_prfL gives none, so mixed uses
rawRef and UpperWalk.rawAt gives that same scatter entry.

For any sequence of queries, evaluation of seqM from j for n
entries is List.ofFn over Fin n with index j+i.val. At n+1 use
List.ofFn_succ and the induction hypothesis at j+1. The remaining
indices coincide by associativity and commutativity. At j = 0
use the call equality pointwise in this list. Apply joinAns and
coefsOf to conclude. Only the physical side uses the actual seed.
