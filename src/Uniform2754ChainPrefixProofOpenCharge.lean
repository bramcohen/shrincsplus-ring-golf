import Uniform2754ChainPrefixProofOpenFoldDay
import Uniform2754ChainPrefixProofOpenScale
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
noncomputable section
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace SheetMass






open GapEdges

open LateCount LateCount.Full Paired Return.OrbitBill
variable {j : ℕ} {A : Ticket → Bucket n → Prop}





open Forest Forest.Walk


variable {g : ℕ} {y : ℤ} {p : ℚ}

def possibleStarts (g : ℕ) := Icc (0:ℤ) (2048-g)
def certifiedSides (g : ℕ) (p : ℚ) (P : ℤ → ℚ) :=
  ∀ y ∈ possibleStarts g, ∃ (S T : Finset Tile) (A B : ℤ → ℤ → ℚ),
    Admits (Walk.front y) S (g-1) y (wholeTile g p) A ∧
    Admits (Walk.back y g) T g (2048-y-g) (wholeTile g p) B ∧
    A (-1) 0 * B (-1) 0 ≤ P y

theorem sharedDays (N : ℕ) (pg : 0 < g)
    {P : ℤ → ℚ} (sidesOK : certifiedSides g p P) :
    ∃ L, (∀ (n : ℕ), n ≤ N → ∀ (k : Fin 3) (j : ℕ), captures k n j g (L.filter (listedBoundary n))) ∧
      (∑ u ∈ L, sectionWeight g p u) ≤ ∑ y ∈ possibleStarts g, P y := by
  have menus (y) (h : y ∈ possibleStarts g) :
      ∃ L, includesDay N g y L ∧ (∑ u ∈ L, sectionWeight g p u) ≤ P y := by
    obtain ⟨S,T,A,B,a,b,c⟩ := sidesOK y h
    obtain ⟨ly,ry⟩ := mem_Icc.mp h
    obtain ⟨L,e,q⟩ := foldDay N pg ly (by omega) a b
    exact ⟨L,e,q.trans c⟩
  choose! U spec le using menus
  let L := (possibleStarts g).biUnion U
  refine ⟨L,?_,?_⟩
  · intro n hn k j x b y xs ys e m reg legalLaw
    have hs : y ∈ possibleStarts g := mem_Icc.mpr ⟨e.start,by have h := e.bound;omega⟩
    refine mem_filter.mpr ⟨mem_biUnion.mpr ⟨y,hs,?_⟩,⟨y,xs,ys,reg,rfl⟩⟩
    have w := unlabel e
    have a := (spec y hs).2 _ _ w.1 w.2 (by simp only [List.length_map];omega) (GapEdges.seen (xs++ys)) (by
      rw [← List.map_append];exact legalLaw.1)
    simpa only [Boundary.read,List.map_append,List.length_map] using a
  have dis : Set.PairwiseDisjoint (possibleStarts g : Set ℤ) U := by
    intro y my z mz ne
    exact disjoint_left.mpr fun a u v => ne (((spec y my).1 a u).symm.trans ((spec z mz).1 a v))
  unfold L
  rw [sum_biUnion dis]
  exact sum_le_sum le
theorem allDays (n : ℕ) (k : Fin 3) (j : ℕ) (pg : 0 < g) (hp : 0 ≤ p)
    {P : ℤ → ℚ} (sidesOK : certifiedSides g p P) :
    ∃ L, captures k n j g L ∧ (∀ u∈L, listedBoundary n u) ∧
      (∑ u ∈ L, sectionWeight g p u) ≤ ∑ y ∈ possibleStarts g, P y := by
  obtain ⟨L,h,f⟩ := sharedDays n pg sidesOK
  exact ⟨_,h n le_rfl k j,fun u hu => (mem_filter.mp hu).2,
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ L) (fun u _ _ => sectionNN hp g u)).trans f⟩
end SheetMass
end
noncomputable section
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace SheetMass






open GapEdges

open LateCount LateCount.Full Paired Return.OrbitBill
variable {j : ℕ} {A : Ticket → Bucket n → Prop}





open Forest Forest.Walk


variable {g : ℕ} {y : ℤ} {p : ℚ}



theorem pooledSections {I : Type} (s : Finset I) (V : I → ℕ → ℚ) (w : I → ℚ)
    (L : Finset Boundary) (g : ℕ) :
    (∑ i ∈ s, w i * ∑ u ∈ L, gapAmount g (V i) u) =
    ∑ u ∈ L, gapAmount g (fun d => ∑ i ∈ s, w i * V i d) u := by
  simp only [gapAmount,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [←gapShiftSum,mul_sum]
  exact sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem bulkSections {I : Type} (s : Finset I) (V : I → ℕ → ℚ) (w : I → ℚ)
    (L : Finset Boundary) (g : ℕ) {C : ℚ} (hc : 0 ≤ C)
    (env : ∀ d, gapShifted g d (fun t => ∑ i ∈ s, w i * V i t) * 134^d ≤ C)
    {bill : ℚ} (h : (∑ u ∈ L, sectionWeight g (1/134) u) ≤ bill) :
    (∑ i ∈ s, w i * ∑ u ∈ L, gapAmount g (V i) u) ≤ C * bill := by
  rw [pooledSections]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h hc)
  rw [mul_sum]
  refine sum_le_sum fun u _ => ?_
  rw [exactSection,gapAmount,mul_left_comm C,div_pow,one_pow,← mul_div_assoc C,mul_one]
  exact mul_le_mul_of_nonneg_left ((le_div_iff₀ (by positivity)).mpr (env _)) (flaggedNN g u)
end SheetMass
end
noncomputable section
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace SheetMass






open GapEdges

open LateCount LateCount.Full Paired Return.OrbitBill
variable {j : ℕ} {A : Ticket → Bucket n → Prop}





open Forest Forest.Walk


variable {g : ℕ} {y : ℤ} {p : ℚ}


theorem localSections {I : Type} (l : 32 ≤ j) (hi : j < 34) (pg : 0 < g) (small : g ≤ 28)
    (visible : ∀ b, Exposed k (j+1) (fun x => A x b))
    (needed : ∀ b x, byWidth j g k n b x → A x b)
    (s : Ticket → Finset I) (v : ∀ x, I → LateCount.Full.Population k n j x)
    (cover : ∀ x b, A x b → ∃ a ∈ s x, history (v x a).H b)
    (M : ℕ → ℚ) (nn : ∀ d ≤ n, 0 ≤ M d)
    (upper : ∀ d ≤ n, Load.unitCap k * avg (fun x => ∑ a ∈ s x, (v x a).price d) ≤ M d)

    {L : Finset Boundary} (hL : captures k n j g (L.filter (listedBoundary n))) :
    occurrenceCost (byWidth j g) k n ≤
      (∑ u ∈ L, gapAmount g (confined n M) u) * leafFactor n (j+1) := by
  apply (boundaryBill l hi g small hL visible needed s v cover _ (extendMoments s v M upper)).trans
  apply mul_le_mul_of_nonneg_right _ (by unfold leafFactor; positivity)
  have pos (d : ℕ) : 0 ≤ confined n M d := by
    unfold confined
    split
    · exact nn d ‹_›
    exact le_rfl
  refine le_trans (sum_le_sum fun u hu => flaggedPrice g pos (mem_filter.mp hu).2) ?_
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ L) fun u _ _ =>
    mul_nonneg (flaggedNN g u) (gapShiftNN _ _ pos)

theorem groupedCharge {I : Type} (s : Finset I) (V : I → ℕ → ℚ) (w charge : I → ℚ)
    (pg : 0 < g) {P : ℤ → ℚ} (sidesOK : certifiedSides g (1/134) P)
    {C : ℚ} (hc : 0 ≤ C)
    (env : ∀ d, gapShifted g d (fun t => ∑ i ∈ s, w i * V i t) * 134^d ≤ C)
    (bound : ∀ L : Finset Boundary, (∀ (n : ℕ), n ≤ 28 → ∀ k j,
        captures k n j g (L.filter (listedBoundary n))) →
      ∀ i ∈ s, charge i ≤ w i * ∑ u ∈ L, gapAmount g (V i) u) :
    (∑ i ∈ s, charge i) ≤ C * ∑ y ∈ possibleStarts g, P y := by
  obtain ⟨L,hL,bill⟩ := sharedDays 28 pg sidesOK
  exact (sum_le_sum (bound L hL)).trans (bulkSections s V w L g hc env bill)
end SheetMass
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
