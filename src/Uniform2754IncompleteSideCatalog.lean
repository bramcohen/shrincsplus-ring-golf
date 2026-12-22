import Uniform2754IncompleteSideKeyMono

namespace Uniform2754.SideEval

/-- Public numerical fields, independent of the proof of the side bound. -/
structure Quote where
  m : Nat
  L : Nat
  h : Nat
  c : Nat
  price : Nat
  bits : Nat
  amount : Nat

structure CheckedQuote extends Quote where
  positive : 0 < price
  length : 1 ≤ L
  width : L*2^h ≤ 2048
  bound : block m L h c price (2^bits) 0 (2049-L) ≤ amount

def Key.quote {m L h c : Nat} (a : Key m L h c) : CheckedQuote :=
  ⟨⟨m,L,h,c,a.price,a.bits,a.amount⟩,a.positive,a.length,a.width,a.bound⟩

def Quote.Valid (r : Quote) : Prop :=
  ∀ m h c, h ≤ r.h → r.m ≤ m → c ≤ r.c →
    ∃ a : Key m r.L h c, a.price = r.price ∧ a.bits = r.bits ∧ a.amount = r.amount

theorem checkedQuotes (xs : List CheckedQuote) :
    ∀ r ∈ xs.map CheckedQuote.toQuote, r.Valid := by
  intro r hr
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hr
  intro m h c ht age cap
  let a : Key x.m x.L x.h x.c :=
    ⟨x.price,x.bits,x.amount,x.positive,x.length,x.width,x.bound⟩
  exact ⟨a.restrict ht age cap,rfl,rfl,rfl⟩

#print axioms checkedQuotes
end Uniform2754.SideEval
