import TrioMove
namespace Short2755.Primary.TrioCross
open Windows ShrincsGolfCandidate.CodeW Credit Coverage Finset
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open Trio (Phys liftPath dest)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000
variable (i : Fin 31) (p : Phys)
abbrev Helpers := Fin (load i) → Path
abbrev Mask := Finset (Fin (load i))
variable (B : Helpers i) (E : Mask i)
def hits := univ.filter fun n => addr i (B n) = dest i p
def contacts := hits i p B ∪ hits i (mate p) B
def assign (n : Fin (load i)) : Path :=
    if n ∈ hits i p B ↔ n ∈ E then B n else swap (B n)

theorem disjointHits : Disjoint (hits i p B) (hits i (mate p) B) := by
  apply disjoint_left.mpr
  intro n hp hq
  exact (sibling i p).distinct ((mem_filter.mp hp).2.symm.trans (mem_filter.mp hq).2)

theorem flipped (w : Path) : addr i (swap w) = dest i p ↔ addr i w = dest i (mate p) := by
  constructor
  · intro h
    have a := reverses (swap w) i (liftPath p) h
    rw [swapTwice] at a
    exact a
  · intro h
    have a := reverses w i (swap (liftPath p)) h
    rw [swapTwice] at a
    exact a
theorem flippedBack (w : Path) : addr i (swap w) = dest i (mate p) ↔ addr i w = dest i p := by
  have h := flipped i p (swap w)
  rw [swapTwice] at h
  exact h.symm
theorem stay : contacts i p (assign i p B E) = contacts i p B := by
  ext n
  simp only [contacts,mem_union,hits,mem_filter,mem_univ,true_and]
  unfold assign
  split
  · rfl
  · rw [flipped,flippedBack,or_comm]
private theorem logicPair {a b c : Prop} (u : c → a ∨ b) (v : ¬(a ∧ b)) (w : ¬ (a ↔ c)) : b ↔ c := by tauto
theorem assigned (he : E ⊆ contacts i p B) : hits i p (assign i p B E) = E := by
  ext n
  have h : n ∈ E → addr i (B n) = dest i p ∨ addr i (B n) = dest i (mate p) := by
    simpa only [contacts,hits,mem_union,mem_filter,mem_univ,true_and] using
      (show n ∈ E → n ∈ contacts i p B from fun hn => he hn)
  have nh : ¬ (addr i (B n) = dest i p ∧ addr i (B n) = dest i (mate p)) :=
    fun t => (sibling i p).distinct (t.1.symm.trans t.2)
  simp only [hits,mem_filter,mem_univ,true_and,assign]
  split
  · assumption
  · next no =>
      rw [flipped]
      exact logicPair h nh no
theorem undoAssign (he : E ⊆ contacts i p B) :
    assign i p (assign i p B E) (hits i p B) = B := by
  funext n
  rw [assign,assigned i p B E he,assign]
  split_ifs <;> first | rfl | exact swapTwice _ | tauto

abbrev Batch := Σ _ : Helpers i, Mask i
def pool : Finset (Batch i) := univ.sigma fun D => (contacts i p D).powerset
def exchange (x : Batch i) : Batch i := ⟨assign i p x.1 x.2,hits i p x.1⟩
theorem send (x : Batch i) (_ : x ∈ pool i p) : exchange i p x ∈ pool i p := by
  simp only [exchange,pool,mem_sigma,mem_univ,true_and,mem_powerset,stay]
  exact subset_union_left
theorem back (x : Batch i) (hx : x ∈ pool i p) : exchange i p (exchange i p x) = x := by
  obtain ⟨D,F⟩ := x
  have h : F ⊆ contacts i p D := mem_powerset.mp (mem_sigma.mp hx).2
  simp only [exchange,assigned i p D F h,undoAssign i p D F h]
theorem fair (g : Helpers i → ℚ) :
    umean (Helpers i) g = umean (Helpers i) (fun D =>
    (∑ F ∈ (contacts i p D).powerset, g (assign i p D F)) / 2^(contacts i p D).card) := by
  have iden (D : Helpers i) :
      (∑ _ ∈ (contacts i p D).powerset, g D / 2^(contacts i p D).card) = g D := by
    rw [sum_const,card_powerset,nsmul_eq_mul]
    push_cast
    field_simp
  unfold umean
  congr 1
  conv_lhs => arg 2; ext D; rw [←iden D]
  simp only [Finset.sum_div]
  rw [sum_sigma' (σ:=fun _ : Helpers i => Mask i),sum_sigma' (σ:=fun _ : Helpers i => Mask i)]
  apply sum_nbij' (exchange i p) (exchange i p) (send i p) (send i p) (back i p) (back i p)
  rintro ⟨D,F⟩ hx
  have h : F ⊆ contacts i p D := mem_powerset.mp (mem_sigma.mp hx).2
  simp only [exchange,stay,undoAssign i p D F h]
#print axioms fair
end
end Short2755.Primary.TrioCross
