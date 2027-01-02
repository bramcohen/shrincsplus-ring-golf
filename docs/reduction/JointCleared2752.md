# Clearing a slot without moving the quiet class (6.2.2.13)

For a free bit f in {0,1,2,4,8} put effective f cost equal to cost
if f=0, otherwise clearBit f 16 cost. The address for i < 16 is

    off f i = i ∸ (i &&& f).

    theorem clearAt (f : Nat) (cost : List Nat) (i : Nat)
        (hf : f ∈ [0,1,2,4,8]) (hc : cost.length = 16) (hi : i < 16) :
        (effective f cost).getD i 0 = cost.getD (off f i) 0

Prove effective commutes with mapping any natural function. For
clearBit induct on fuel, observing that take and drop commute with
map. On the list of addresses 0 through 15, each of the five choices
returns exactly the list mapped by off f, a closed calculation.
Write an arbitrary cost list as the map of its defaulting lookup
over those addresses using its length. By composition the result
is the same map precomposed with off f. This avoids case analysis
on the sixteen prices. If q = required M is disjoint from M.free
the quiet charge at q is unchanged. This is a statement about the
charge only. The quiet class itself is tested before clearing.

The cost list from masks has length sixteen because each fee doubles
the previous length starting from one, and the optional required
bit filter uses map over zipIdx. The required address is below
sixteen by its definition, including the no-requirement case.
