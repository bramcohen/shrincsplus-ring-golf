import ShrinkEdgeSupport2752

/-! Shrink2752.md, Contract metadata from one edge invariant. -/
namespace Uniform2754.ChainDetailed.Product.CellCommon
set_option autoImplicit false
set_option maxHeartbeats 1400000

def EdgeBounds (E : EdgeBank) : Prop :=
  ∀ (s : Fin 5) (r : Fin 3) (k : Fin 9) (m : Fin 5),
    ((E.get (((s.val*3+r.val)*9+k.val)*5+m.val)).all fun e =>
      decide (e.a+e.b ≤ k.val+m.val) && e.shifts.all fun p => decide (p.1 < 20)) = true

theorem bounded_group (E : EdgeBank) (h : EdgeBounds E)
    (q j k x y m role older sh : Nat)
    (act : activeContractCoreB q (min q 9) j k x y m role older = true) :
    ((E.get (groupIdx sh role k m)).all fun e =>
      decide (e.a+e.b ≤ k+m) && e.shifts.all fun p => decide (p.1 < 20)) = true := by
  simp only [activeContractCoreB,Bool.and_eq_true,decide_eq_true_eq] at act
  have hs : shapeCompactIdx5 sh < 5 := by
    unfold shapeCompactIdx5
    repeat' split <;> try decide
  exact h ⟨_,hs⟩ ⟨role,by omega⟩ ⟨k,by omega⟩ ⟨m,by omega⟩

theorem meta_at (q u j : Nat) (S : NatBank) (E : EdgeBank) (i : Nat)
    (hj : j ≤ 10) (h : EdgeBounds E) :
    checkContractMeta q u (min q 9) j S E i = true := by
  simp only [checkContractMeta]
  split
  · rfl
  split
  next ha =>
    have t := bounded_group E h q j _ _ _ _ _ _ (shapeOf u j) ha
    rw [List.all_eq_true] at t ⊢
    intro e he
    have v := t e he
    rw [Bool.and_eq_true] at v ⊢
    exact ⟨edge_support q j _ _ _ _ _ _ e hj ha (of_decide_eq_true v.1),v.2⟩
  next => rfl

theorem meta_range (q u j : Nat) (S : NatBank) (E : EdgeBank) (lo hi : Nat)
    (hj : j ≤ 10) (h : EdgeBounds E) :
    checkRange lo hi (checkContractMeta q u (min q 9) j S E) = true := by
  rw [checkRange,List.all_eq_true]
  exact fun i _ => meta_at q u j S E (lo+i) hj h

#print axioms bounded_group
#print axioms meta_at
#print axioms meta_range
end Uniform2754.ChainDetailed.Product.CellCommon
