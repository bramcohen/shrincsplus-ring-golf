import Uniform2754IncompleteSideActive
namespace Uniform2754.SideEval.Wide.Lane
variable {p : Lane} {r : Nat} {ys : Live}

def Covers (p : Lane) (r : Nat) (ys : Live) :=
  ∀ b, r < b → b ≤ p.stop → start b ≤ r+p.gap → 0 < p.charge b (r+p.gap) →
    ∃ z, (b,z) ∈ ys ∧ p.charge b (r+p.gap) ≤
      digit p.w (p.index b) (lookup (r+p.gap) z)

theorem Active.covers (h : p.Active r ys) : p.Covers r ys := by
  intro b lo hi reach _
  obtain ⟨z,hz,pay⟩ := h.found b lo hi reach
  exact ⟨z,hz,pay _ ⟨reach,by omega⟩⟩

def items (p : Lane) (r : Nat) (ys : Live) :=
  collect (p.t*p.w) r (p.floorAt r) (r+p.gap) ys

theorem readTotal (ok : p.Valid) (order : Ordered start ys) (len : ys.length ≤ p.last)
    (bound : ∀ e ∈ ys, ∀ q, Below p.w p.B (lookup q e.2))
    (a i : Nat) (ha : p.floorAt r ≤ a) :
    digit p.w i (p.seed+tally a (p.items r ys)) =
      digit p.w i p.seed + total (contribution p.w i (p.t*p.w) r a (r+p.gap)) ys := by
  have limit := collectedLimit p.w p.B p.t r (p.floorAt r) (r+p.gap) ys ok.pos
    (fun e he _ => bound e he _)
  have slots : (p.items r ys).length ≤ p.last :=
    Nat.le_trans (collectedLength _ _ _ _ _) len
  have room := Nat.le_trans (Nat.mul_le_mul_right p.B (Nat.succ_le_succ slots)) ok.space
  rw [items,readDigits a i limit ok.base room,collectedTotal _ _ _ _ _ _ _ _ order ha]

theorem readCover (ok : p.Valid) (order : Ordered start ys) (len : ys.length ≤ p.last)
    (bound : ∀ e ∈ ys, ∀ q, Below p.w p.B (lookup q e.2))
    (cover : p.Covers r ys) (hr : r ≤ p.stop) (a : Nat) (ha : p.floorAt r ≤ a) :
    p.read r a ≤ digit p.w (p.index r) (p.seed+tally a (p.items r ys)) := by
  rw [readTotal ok order len bound a _ ha]
  by_cases e : r = p.stop
  · subst r
    refine Nat.le_trans ?_ (Nat.le_add_right _ _)
    simpa [read,original,stateAt,build,Row.read,tally,index] using ok.unit
  unfold read
  rw [originalValue _ _ _ _ _ _ (by omega)]
  obtain ⟨unique,mem⟩ := originalList p.f p.gap p.stop p.scale r hr
  refine Nat.le_trans (dominated Prod.fst _ Prod.fst _ _ _ unique ?_) (Nat.le_add_left _ _)
  intro u hu pos
  obtain ⟨lo,hi,reach,row⟩ := mem u hu
  have le : a ≤ start u.1 := by
    by_cases h : a ≤ start u.1
    · exact h
    simp [scalarTerm,h] at pos
  have eq : scalarTerm p.f p.gap r a u = p.charge u.1 (r+p.gap) := by
    rw [scalarTerm,if_pos le,row]
    rfl
  rw [eq] at pos ⊢
  obtain ⟨z,hz,pay⟩ := cover _ lo hi reach pos
  refine ⟨(u.1,z),hz,rfl,?_⟩
  simp only [contribution,if_pos le]
  rw [shiftedQuery (Nat.le_of_lt lo) hi]
  exact pay

#print axioms readCover
end Uniform2754.SideEval.Wide.Lane
