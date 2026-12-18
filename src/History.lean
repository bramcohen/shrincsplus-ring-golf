import CreditAudit
import Whole
namespace Short2755.Primary.HistoryPay
open ShrincsGolfCandidate.CodeW ShrincsGolfCandidate.CodeW.Mean Whole2049 PaymentAudit Finset
set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

def raw (u : ℕ) (c : Choice) := 256*(c.u.val%u)+16*c.leaf 0+c.leaf 1
theorem four (x y : ℕ) (hy : y < 16) :
    2*(2*(2*(2*x+y/8%2)+y/4%2)+y/2%2)+y%2 = 16*x+y := by
  have h : ∀ z < 16, 2*(2*(2*(z/8%2)+z/4%2)+z/2%2)+z%2 = z := by decide
  linarith only [h y hy]
theorem launch2 (u : ℕ) (c : Choice) (hu : u = 16 ∨ u = 32) :
    ownerAt u c 2 = raw u c % 2049 := by
  have hh : c.u.val % u < 32 := by rcases hu with rfl|rfl <;> omega
  have a : c.leaf 0 < 16 := leaf_lt c 0
  have b : c.leaf 1 < 16 := leaf_lt c 1
  norm_num [ownerAt,through,step,bit,roundL,Whole2049.next,raw]
  rw [four _ _ b,four _ _ a,Nat.mod_eq_of_lt (show 16*(c.u.val%u)+c.leaf 0 < 512 by omega)]
  congr 1
  ring

theorem move (u : ℕ) (c : Choice) {r : ℕ} (lo : 2 ≤ r) (hi : r ≤ 12) :
    ownerAt u c (r+1) = (8 * ownerAt u c r + c.leaf r) % 2049 := by
  have h : r < 14 := by omega
  have t : 1 ≤ r := by omega
  have e := leaf_lt c r
  rw [ownerAt]
  norm_num [roundL,not_lt.mpr lo,h,through,step,bit,Whole2049.next,t,hi,lo] at e ⊢
  have h3 : ∀ z < 8, 2*(2*(z/4%2)+z/2%2)+z%2 = z := by decide
  have zz := h3 _ e
  omega

theorem bound (u : ℕ) (c : Choice) {r : ℕ} (lo : 2 ≤ r) (hi : r ≤ 13) :
    ownerAt u c r < 2049 := by
  by_cases e : r = 2
  · rw [e,ownerAt]; exact Nat.mod_lt _ (by decide)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
  rw [move u c (by omega) (by omega)]
  exact Nat.mod_lt _ (by decide)

theorem rewind (u : ℕ) (c d : Choice)
    (tailEq : ∀ r, 2 ≤ r → r ≤ 12 → c.leaf r = d.leaf r)
    (r : ℕ) (lo : 2 ≤ r) (hi : r ≤ 13)
    (eq : ownerAt u c r = ownerAt u d r) : ownerAt u c 2 = ownerAt u d 2 := by
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases e : r+1 = 2
    · rwa [e] at eq
    apply ih (by omega) (by omega)
    have a : 2 ≤ r := by omega
    have b : r ≤ 12 := by omega
    rw [move u c a b,move u d a b,tailEq r a b] at eq
    have l : d.leaf r < 8 := by
      simpa [roundL,not_lt.mpr a,show r < 14 by omega] using leaf_lt d r
    exact congrArg Fin.val (inject ⟨d.leaf r,l⟩ (a₁:=⟨_,bound u c a (by omega)⟩)
      (a₂:=⟨_,bound u d a (by omega)⟩) (Fin.ext eq))


abbrev Tag := Fin 8 × (Fin 11 → Fin 8) × Fin 2 × Fin 4 × (Fin 15 → Fin 255)
def tag {u : ℕ} (hu : u = 16 ∨ u = 32) (c : Choice) : Tag :=
  (⟨(c.u.val/u)*(u/8) + raw u c / 2049, by
    have a : c.leaf 0 < 16 := leaf_lt c 0
    have b : c.leaf 1 < 16 := leaf_lt c 1
    unfold raw; rcases hu with rfl|rfl <;> omega⟩,
   fun j => ⟨c.leaf (j.val + 2), by
     simpa [roundL,show ¬ j.val + 2 < 2 by omega,show j.val + 2 < 14 by omega] using leaf_lt c (j.val+2)⟩,
   ⟨c.leaf 13%2,by omega⟩,⟨c.leaf 14,leaf_lt c 14⟩,c.wd)

def packed (u : ℕ) (c : Choice) := (ownerAt u c 13,c.leaf 13 / 2)

theorem recover {u : ℕ} (hu : u = 16 ∨ u = 32) (c d : Choice)
    (hp : packed u c = packed u d) (ht : tag hu c = tag hu d) : c = d := by
  obtain ⟨o,p⟩ := Prod.mk.inj hp
  simp only [tag,Prod.mk.injEq,Fin.mk.injEq] at ht
  obtain ⟨q,tailEq,z,last⟩ := ht
  have l : c.leaf 14 = d.leaf 14 := congrArg Fin.val (Prod.mk.inj last).1
  have w := (Prod.mk.inj last).2
  have mid : ∀ r, 2 ≤ r → r ≤ 12 → c.leaf r = d.leaf r := by
    intro r a b
    have e := congrArg Fin.val (congrFun tailEq ⟨r-2,by omega⟩)
    simp only [Nat.sub_add_cancel a] at e
    exact e
  have eq := rewind u c d mid 13 (by decide) (by decide) o
  rw [launch2 u c hu,launch2 u d hu] at eq
  have a : c.leaf 0 < 16 := leaf_lt c 0
  have b : c.leaf 1 < 16 := leaf_lt c 1
  have g : d.leaf 0 < 16 := leaf_lt d 0
  have h : d.leaf 1 < 16 := leaf_lt d 1
  have ini : c.u.val = d.u.val ∧ c.leaf 0 = d.leaf 0 ∧ c.leaf 1 = d.leaf 1 := by
    have f : raw u c / 2049 < u/8 ∧ raw u d / 2049 < u/8 := by
      unfold raw; rcases hu with rfl|rfl <;> omega
    have j : c.u.val/u = d.u.val/u := by rcases hu with rfl|rfl <;> omega
    rw [j] at q
    have k := Nat.add_left_cancel q
    have m : raw u c = raw u d := by omega
    unfold raw at m
    rcases hu with rfl|rfl <;> omega
  apply choiceEquiv.injective
  refine Prod.ext (Fin.ext ini.1) (Prod.ext ?_ w)
  change c.lf = d.lf
  funext i
  apply Fin.ext
  rw [←leaf_eq,←leaf_eq]
  by_cases mm : 2 ≤ i.val ∧ i.val ≤ 12
  · exact mid _ mm.1 mm.2
  have ii : i.val = 0 ∨ i.val = 1 ∨ i.val = 13 ∨ i.val = 14 := by omega
  rcases ii with e|e|e|e <;> rw [e] <;> omega


theorem product {A B C : Type} [Fintype C] (S : Finset A) (P : Finset B)
    (f : A → B) (g : A → C) (incl : ∀ c ∈ S, f c ∈ P)
    (inj : ∀ c d, f c = f d → g c = g d → c = d) :
    S.card ≤ P.card * Fintype.card C := by
  rw [←card_univ,←card_product]
  apply card_le_card_of_injOn (fun c => (f c,g c))
  · intro c hc
    exact mem_product.mpr ⟨incl c hc,mem_univ (g c)⟩
  · intro c _ d _ h
    exact inj c d (Prod.mk.inj h).1 (Prod.mk.inj h).2

-- Any history predicate, including a test on the entire suffix, can thin
-- a helper. Neither independence of the test nor a Markov law is used.
theorem profile {u : ℕ} (hu : u = 16 ∨ u = 32)
    (S : Finset Choice) (P : Finset (ℕ × ℕ)) (incl : ∀ c ∈ S, packed u c ∈ P) :
    S.card * 8192 ≤ P.card * Fintype.card Choice := by
  have e := product S P (packed u) (tag hu) incl (recover hu)
  rw [card_choice]
  norm_num [Tag,Fintype.card_fun] at e ⊢
  omega

def units (S : Finset Choice) : ℚ := (S.card:ℚ) * 8192 / (Fintype.card Choice:ℚ)

theorem charge {u : ℕ} (hu : u = 16 ∨ u = 32)
    {ι : Type} [Fintype ι] (S : ι → Finset Choice) (P : ι → Finset (ℕ × ℕ))
    (incl : ∀ i, ∀ c ∈ S i, packed u c ∈ P i)
    (v : ι → ℚ) (z blank f : ℚ)
    (low : 0 ≤ blank) (inc : ∀ i, blank ≤ v i)
    (total : z + ∑ i, units (S i) ≤ 4*f) (hf : 0 < f) :
    (z * blank + ∑ i, units (S i)*v i)/8192 ≤ f/2048 *
      (((4*f - ∑ i, ((P i).card : ℚ))*blank +
        ∑ i, ((P i).card : ℚ)*v i)/(4*f)) := by
  apply pay _ (fun i => ((P i).card : ℚ)) _ _ _ _ low inc _ total hf
  intro i
  have cp : (0:ℚ) < Fintype.card Choice := by rw [card_choice]; positivity
  apply (div_le_iff₀ cp).mpr
  exact_mod_cast profile hu (S i) (P i) (incl i)

-- A larger screening pool is harmless when actual selected slots form
-- disjoint subevents of the diffuse never-touch set.
theorem subpayment {ι : Type} [Fintype ι] (S : ι → Finset Choice)
    (B D : Finset Choice) (f : ℚ)
    (inD : ∀ i, S i ⊆ D) (blank : B ⊆ D)
    (sep : ∀ i, Disjoint B (S i)) (dist : Set.PairwiseDisjoint Set.univ S)
    (never : units D ≤ 4*f) :
    units B + ∑ i, units (S i) ≤ 4*f := by
  have le : B.card + ∑ i, (S i).card ≤ D.card := by
    have hd : Disjoint B (univ.biUnion S) := by
      rw [disjoint_biUnion_right]; exact fun i _ => sep i
    have ed : (↑(univ : Finset ι) : Set ι).PairwiseDisjoint S := by simpa using dist
    rw [←card_biUnion ed,←card_union_of_disjoint hd]
    apply card_le_card
    exact union_subset blank (biUnion_subset.mpr fun i _ => inD i)
  apply le_trans _ never
  unfold units
  rw [←sum_div,←sum_mul,←add_div,←add_mul]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ (by norm_num)
  exact_mod_cast le


open Headroom
-- These four sets are actual Choice events before renormalisation.
-- R contains all untouched paths, D the selected diffuse ones, O and
-- A untouched paths with the same initial owner and external aliases.
theorem neverTransfer {u : ℕ} (hu : u = 16 ∨ u = 32)
    (R D O A : Finset Choice)
    (cover : D ∪ O ∪ A ⊆ R) (separate : Disjoint D O)
    (disjA : Disjoint (D ∪ O) A)
    (uniform : units R / 4 ≤ 2049 - 111 + repeats)
    (owner : (2048-8-110)/(u:ℚ) ≤ units O / 4)
    (external : 8*aliasCount u/(u:ℚ)*(1-aliasLoss) ≤ units A / 4) :
    units D ≤ 4 * credit u ∧ units D ≤ 4 * PaymentAudit.base u := by
  have bound : units D / 4 + units O / 4 + units A / 4 ≤ units R / 4 := by
    have e := card_le_card cover
    rw [card_union_of_disjoint disjA,card_union_of_disjoint separate] at e
    unfold units
    rw [←add_div,←add_div,←add_div,←add_div,←add_mul,←add_mul]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ (by norm_num)
    exact_mod_cast e
  obtain ⟨x,y⟩ := eitherCap hu uniform owner external bound
  constructor <;> linarith only [x,y]

#print axioms profile
#print axioms charge
#print axioms subpayment
#print axioms neverTransfer
end Short2755.Primary.HistoryPay
