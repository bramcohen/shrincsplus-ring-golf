import Uniform2754TransportPartitionSum
namespace Uniform2754.Menu.Transport.QueueSite.Layout
open Search Finset
open scoped Classical
noncomputable section
set_option exponentiation.threshold 550
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
section
section
variable {K A : Type} [Fintype K] [DecidableEq K] (w : Layout K) (b : Base)
    (d : Driver K A) (z : A) (n : ℕ) (choose : A → K → Half × Half)
    (again : List K) (fs : List (Visit w)) (s : Finset Table) (accept : Cursor K A → Prop)

def successful : Finset Table := s.filter fun T => ∃ out, accept out ∧ w.Complete b T d z n out choose

def isClass (c : Finset Table) : Prop :=
  ∃ T ∈ s, ∃ out, accept out ∧ ∃ g : w.Complete b T d z n out choose,
    c = w.historyEvent b T d g again fs ∩ s

set_option linter.constructorNameAsVariable false in
theorem class_cover (U : Table) :
    U ∈ w.successful b d z n choose s accept ↔
      ∃ c, w.isClass b d z n choose again fs s accept c ∧ U ∈ c := by
  rw [successful,mem_filter]
  constructor
  · rintro ⟨us,out,ha,g⟩
    refine ⟨_,⟨U,us,out,ha,g,rfl⟩,?_⟩
    rw [mem_inter]
    exact ⟨w.self_member b U d g again fs,us⟩
  · rintro ⟨_,⟨T,_,out,ha,g,rfl⟩,hu⟩
    rw [mem_inter] at hu
    obtain ⟨h,_⟩ := w.member_center b T U d g again fs hu.1
    exact ⟨hu.2,out,ha,h⟩

set_option linter.constructorNameAsVariable false in
theorem class_bound (f : Table → ℚ) (cap : ℚ)
    (localBound : ∀ T ∈ s, ∀ out, accept out → ∀ g : w.Complete b T d z n out choose,
      let c := w.historyEvent b T d g again fs ∩ s
      (∑ i ∈ c, f i) ≤ cap * c.card) :
    (∑ i ∈ w.successful b d z n choose s accept, f i) ≤
      cap * (w.successful b d z n choose s accept).card := by
  apply sum_classes _ _ (w.class_cover b d z n choose again fs s accept)
  · rintro _ ⟨T,_,out,_,g,rfl⟩ _ ⟨V,_,other,_,h,rfl⟩ U u v
    rw [mem_inter] at u v
    rw [(w.event_identical b T U d g again fs h u.1 v.1).2.1]
  · rintro _ ⟨T,ht,out,ha,g,rfl⟩
    exact localBound T ht out ha g

#print axioms class_bound
end

theorem weighted_class {I D : Type} [DecidableEq I] (ix : Finset D)
    (all : Finset I) (piece : D → Finset I) (s : Finset I)
    (cover : all = ix.biUnion piece)
    (dis : ∀ x y, x ≠ y → Disjoint (piece x) (piece y))
    (nonempty : (all ∩ s).Nonempty)
    (p : D → ℚ) (law : ∀ x ∈ ix, ((piece x ∩ s).card : ℚ) / (all ∩ s).card = p x)
    (f : I → ℚ) (g : D → ℚ) (cap : ℚ)
    (upper : ∀ x ∈ ix, ∀ i ∈ piece x ∩ s, f i ≤ g x)
    (price : (∑ x ∈ ix, p x * g x) ≤ cap) :
    (∑ i ∈ all ∩ s, f i) ≤ cap * (all ∩ s).card := by
  have split : all ∩ s = ix.biUnion (fun x => piece x ∩ s) := by
    rw [cover]
    ext i
    simp only [mem_inter,mem_biUnion]
    grind
  have dj : Set.PairwiseDisjoint (↑ix : Set D) (fun x => piece x ∩ s) :=
    fun x _ y _ h => (dis x y h).mono inter_subset_left inter_subset_left
  have pos : (0 : ℚ) < (all ∩ s).card := Nat.cast_pos.mpr (card_pos.mpr nonempty)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right price pos.le)
  conv_lhs => rw [split,sum_biUnion dj]
  rw [sum_mul]
  apply sum_le_sum
  intro x hx
  refine le_trans (sum_le_sum (upper x hx)) ?_
  rw [sum_const,nsmul_eq_mul,←law x hx,mul_right_comm,div_mul_cancel₀ _ pos.ne']

variable {K S : Type} (w : Layout K)
  (a : K → Accepted) (u : Setup K S)

set_option linter.constructorNameAsVariable false in
theorem part_disjoint (base : ∀ x y, u.base x = u.base y) (x y : K × Coord → Label)
    (ne : x ≠ y) : Disjoint (w.part a u x) (w.part a u y) := by
  apply disjoint_left.mpr
  intro U hx hy
  rw [part,mem_filter] at hx hy
  apply ne
  funext j
  suffices h : ∀ n : ℕ, ∀ l : K × Coord, depth l < n → x l = y l from h _ j (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intro l hl; omega
  | succ n ih =>
    intro l hl
    have eq := w.earlier a u base x y l (fun k hk => ih k (by omega))
    exact (hx.2.1 l).symm.trans ((congrArg (fun i => label (U i)) eq).trans (hy.2.1 l))

#print axioms weighted_class
#print axioms part_disjoint
end

variable {K A : Type} [Fintype K] [DecidableEq K] (w : Layout K) (b : Base)
    (d : Driver K A) (z : A) (n : ℕ) (choose : A → K → Half × Half)
    (again : List K) (fs : List (Visit w)) (s : Finset Table) (accept : Cursor K A → Prop)

def Priced (f : Table → ℚ) (cap : ℚ) : Prop :=
  ∀ T ∈ s, ∀ out, accept out → ∀ g : w.Complete b T d z n out choose,
    let E := (w.build (w.menus b T d g) (w.summary b T d g again fs)).excluded
    ∃ fee : (K × Coord → Label) → ℚ,
      (∀ x ∈ box E, ∀ U ∈ w.historyPart b T d g again fs x ∩ s, f U ≤ fee x) ∧
      (∑ x ∈ box E, (∏ j, mass (x j) / norm (E j)) * fee x) ≤ cap

set_option linter.constructorNameAsVariable false in
theorem price_bound (outside : MeasurableOn (fun k => ¬LocalKey k) s)
    (f : Table → ℚ) (cap : ℚ)
    (price : w.Priced b d z n choose again fs s accept f cap) :
    (∑ i ∈ w.successful b d z n choose s accept, f i) ≤
      cap * (w.successful b d z n choose s accept).card := by
  apply w.class_bound b d z n choose again fs s accept
  intro T ht out ha g
  obtain ⟨fee,upper,cost⟩ := price T ht out ha g
  let a := w.menus b T d g
  let u := w.summary b T d g again fs
  let E := (w.build a u).excluded
  have hn : (w.historyEvent b T d g again fs ∩ s).Nonempty := by
    refine ⟨T,?_⟩
    rw [mem_inter]
    exact ⟨w.self_member b T d g again fs,ht⟩
  apply weighted_class (box E) (w.historyEvent b T d g again fs) (w.historyPart b T d g again fs)
    s rfl (w.part_disjoint a u (fun _ _ => rfl)) hn
    (fun x => ∏ j, mass (x j) / norm (E j)) _ f fee cap upper cost
  exact fun x hx => w.conditional_count b T d g again fs s ⟨T,ht⟩ outside (x:=x) hx

#print axioms price_bound
end
end Uniform2754.Menu.Transport.QueueSite.Layout
