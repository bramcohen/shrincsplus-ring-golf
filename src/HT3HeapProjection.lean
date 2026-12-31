import Top2752Recovery

/-! Project any recursive representation to local node facts and
valid child indices. Use the conjunction of representation and
indexing as R. The heap predicates have no machine arguments. -/
namespace Alias29.U2752.Top.HeapReturn
set_option autoImplicit false

def Links (es left right : List Ent) : Prop :=
  ∀ e ∈ es, e.li < left.length ∧ e.ri < right.length

def Aligned (P : Nat → NodeB → Prop) : Shape → St → Prop
  | .tip j, .tip es => P j ⟨es,0,[],0,[]⟩
  | .join j sl sr, .join es l r s q =>
    P j ⟨es,s,q,0,[]⟩ ∧ Links es l.es r.es ∧ Aligned P sl l ∧ Aligned P sr r
  | _, _ => False

structure Rules (R : Shape → St → Prop) (P : Nat → NodeB → Prop) : Prop where
  tip : ∀ j st, R (.tip j) st → ∃ es, st = .tip es ∧ P j ⟨es,0,[],0,[]⟩
  join : ∀ j sl sr st, R (.join j sl sr) st → ∃ es l r s q,
    st = .join es l r s q ∧ P j ⟨es,s,q,0,[]⟩ ∧ Links es l.es r.es ∧ R sl l ∧ R sr r

variable {R : Shape → St → Prop} {P : Nat → NodeB → Prop}

theorem Rules.project (rules : Rules R P) {S : Shape} {st : St} (h : R S st) :
    Aligned P S st := by
  induction S generalizing st with
  | tip j =>
    obtain ⟨es,rfl,node⟩ := rules.tip j st h
    exact node
  | join j sl sr left right =>
    obtain ⟨es,l,r,s,q,rfl,node,idx,hl,hr⟩ := rules.join j sl sr st h
    exact ⟨node,idx,left hl,right hr⟩

structure Frame (P : Nat → NodeB → Prop) (A : Heap) (j : Nat) : Prop where
  node : P j (A j)
  frozen : (A j).done = 0
  unused : (A j).use = []
  tip : 412 ≤ j → (A j).s = 0 ∧ (A j).q = []
  links : j < 412 → Links (A j).es (A (2*j)).es (A (2*j+1)).es

end Alias29.U2752.Top.HeapReturn
