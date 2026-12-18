import Uniform2754ChainRepairGapBands
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Forest
namespace Walk
def charge (p : Tile → ℚ) (xs : List Tile) := (xs.map p).prod

variable {D : Band Tile} {g stop l r : ℤ} {U : Finset Tile}
  {p : Tile → ℚ} {V : ℤ → ℤ → ℚ}
def feasible (D : Band Tile) (U : Finset Tile) (g l r : ℤ) :=
  U.filter fun a => D.reaches g r a ∧ l < D.left a

structure Admits (D : Band Tile) (U : Finset Tile) (g stop : ℤ) (p : Tile → ℚ)
    (V : ℤ → ℤ → ℚ) : Prop where
  contains : ∀ a,D.allowed a → a∈U
  ends : ∀ a,D.allowed a → D.right a ≤ stop
  positive : ∀ a∈U,0 ≤ p a
  nonneg : ∀ l r,-1 ≤ l → l ≤ stop+g → 0 ≤ r → r ≤ stop → 0 ≤ V l r
  last : ∀ l,-1 ≤ l → l ≤ stop+g → 1 ≤ V l stop
  step : ∀ l r,-1 ≤ l → l ≤ stop+g → 0 ≤ r → r < stop →
    (∑ a∈feasible D U g l r,p a * V (r+g) (D.right a)) ≤ V l r

theorem count (f : Admits D U g stop p V) (hg : 0 ≤ g) (d : ℕ)
    (hl : -1 ≤ l) (hr : 0 ≤ r) (hu : l ≤ stop+g) (he : r ≤ stop) :
    ∃ T : Finset (List Tile),
      (∀ xs,xs ∈ T ↔ D.Trail g stop l r xs ∧ xs.length ≤ d) ∧
      (∑ xs∈T,charge p xs) ≤ V l r := by
  induction d generalizing l r
  case zero =>
    by_cases e : r=stop
    · subst r
      refine ⟨{[]},?_,by simpa [charge] using f.last l hl hu⟩
      intro xs
      rw [mem_singleton]
      constructor
      · rintro rfl; exact ⟨.done,by simp⟩
      rintro ⟨h,_⟩
      cases h with
      | done => rfl
      | take v _ _ => exact False.elim ((not_lt.mpr (f.ends _ v.1)) v.2.2)

    refine ⟨∅,?_,by simpa only [sum_empty] using f.nonneg l r hl hu hr he⟩
    intro xs
    simp only [notMem_empty,false_iff,not_and]
    intro t u
    cases t <;> simp_all
  case succ d ih =>
    by_cases e : r=stop
    · subst r
      refine ⟨{[]},?_,by simpa [charge] using f.last l hl hu⟩
      intro xs
      rw [mem_singleton]
      constructor
      · rintro rfl; exact ⟨.done,by simp⟩
      rintro ⟨h,_⟩
      cases h with
      | done => rfl
      | take v _ _ => exact False.elim ((not_lt.mpr (f.ends _ v.1)) v.2.2)

    let X := feasible D U g l r
    have step (a : Tile) (m : a∈X) := (mem_filter.mp m).2
    have t (a : Tile) (m : a∈X) := ih (l:=r+g) (r:=D.right a)
      (by omega) (hr.trans (step a m).1.2.2.le) (by omega) (f.ends _ (step a m).1.1)
    choose! W spec bill using t
    let P := fun a => (W a).image (List.cons a)
    refine ⟨X.biUnion P,?_,?_⟩
    · intro xs
      rw [mem_biUnion]
      constructor
      · rintro ⟨a,m,w⟩
        obtain ⟨ys,h,rfl⟩ := mem_image.mp w
        obtain ⟨t,z⟩ := (spec a m ys).mp h
        exact ⟨.take (step a m).1 (step a m).2 t,by simpa using z⟩
      rintro ⟨h,z⟩
      cases h with
      | done => contradiction
      | take a b t =>
        have m : _∈X := mem_filter.mpr ⟨f.contains _ a.1,a,b⟩
        exact ⟨_,m,mem_image.mpr ⟨_,(spec _ m _).mpr ⟨t,by simpa using z⟩,rfl⟩⟩
    have dis : Set.PairwiseDisjoint (X: Set Tile) P := by
      intro a _ b _ ne
      apply disjoint_left.mpr
      intro xs u v
      obtain ⟨_,_,rfl⟩ := mem_image.mp u
      obtain ⟨_,_,eq⟩ := mem_image.mp v
      exact ne (List.cons.inj eq).1.symm
    rw [sum_biUnion dis]
    refine le_trans (sum_le_sum ?_) (f.step l r hl hu hr (lt_of_le_of_ne he e))
    intro a m
    unfold P
    rw [sum_image (fun _ _ _ _ h => (List.cons.inj h).2)]
    simpa only [charge,List.map_cons,List.prod_cons,mul_sum] using
      (mul_le_mul_of_nonneg_left (bill a m) (f.positive a (mem_filter.mp m).1))
#print axioms count
end Walk
end Forest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

