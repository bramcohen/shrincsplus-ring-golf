import Uniform2754ChainWarmProofTraceWildReuse

namespace WarmCore.Token

abbrev Tag := Nat × Nat
abbrev Cached := Nat → Tag
abbrev Ledger := Nat → Cached

def tier (q : Nat) (s : Sheet) :=
  allBefore (fun n (z : Tag) => pairOK (s n) q n z.1 z.2 = true) (min (q+1) 26)

def checked (D : Cube) :=
  allBefore (fun q => tier q (D q)) 29

def packed (M : Ledger) (l n : Nat) := (M (l+n) n).1
def totalAt (M : Ledger) (l n : Nat) := (M (l+n) n).2

theorem receipt {D : Cube} {M : Ledger} (ok : checked D M)
    {l n : Nat} (h : l+n ≤ 28) (t : n < 26) :
    pairOK (D (l+n) n) (l+n) n (packed M l n) (totalAt M l n) = true :=
  ok (l+n) (by omega) n (by omega)

#print axioms receipt
