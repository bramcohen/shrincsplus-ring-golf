import Uniform2752InteriorJointHistogram

/-! JointOrbit2752. Minimize orderedCount, preserving the exact mass. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Finset Bands Contacts
open Short2755.Primary.RootGame.Alias29.Reentry
open Paths Batch InteriorFoldRecur
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000
variable {k : Fin 3} {q : ℕ} {c : Case} {u : Trace11} {S : Source k q}
  {w : Weight} {g : ℕ → ℚ}

def stamp (o : Offsets) : Fin 5 × (Fin 6 → ℕ) :=
  (o.1,fun d => Fintype.card (Fibre o.2 d))

abbrev Pattern := ↥((univ : Finset Offsets).image stamp)

def groupOf (o : Offsets) : Pattern := ⟨stamp o,mem_image_of_mem _ (mem_univ o)⟩
def wordsOf (d : Pattern) := (univ : Finset Offsets).filter fun o => stamp o = d.val

theorem hasWords (d : Pattern) : (wordsOf d).Nonempty := by
  obtain ⟨o,ho,h⟩ := mem_image.mp d.property
  exact ⟨o,mem_filter.mpr ⟨ho,h⟩⟩

def repAt (n : ℕ) (d : Pattern) : Offsets :=
  ((wordsOf d).exists_min_image (fun o => orderedCount n o.2) (hasWords d)).choose

theorem repSpec (n : ℕ) (o : Offsets) :
    stamp (repAt n (groupOf o)) = stamp o ∧
      orderedCount n (repAt n (groupOf o)).2 ≤ orderedCount n o.2 := by
  have h := ((wordsOf (groupOf o)).exists_min_image
    (fun x => orderedCount n x.2) (hasWords _)).choose_spec
  exact ⟨(mem_filter.mp h.1).2,h.2 o (mem_filter.mpr ⟨mem_univ _,rfl⟩)⟩

theorem equalShare (E : Finset (Fin q)) (p : Fin q → Fin 6) {x y : Offsets}
    (h : stamp x = stamp y) : histogram E p x = histogram E p y := by
  have counts : (fun d => Fintype.card (Fibre x.2 d)) =
      (fun d => Fintype.card (Fibre y.2 d)) := congrArg Prod.snd h
  unfold histogram
  have eq : ∀ d, Fintype.card (Fibre x.2 d) = Fintype.card (Fibre y.2 d) := congrFun counts
  simp only [eq]

theorem equalDraw (S : Source k q) (c : Case) (u : Trace11) (initial : Finset (Fin q))
    {x y : Offsets} (h : stamp x = stamp y) :
    pairDraw S.family c u (initial,x) = pairDraw S.family c u (initial,y) := by
  funext a r
  rw [pairHistogram,pairHistogram,equalShare _ _ h]
  rfl

theorem repAllowance (k : Fin 3) (q : ℕ) (u : Trace11) (hg : ∀ f, 0 ≤ g f)
    (o : Offsets) :
    allowance k q u g (repAt (finalState u).2.2.1.val (groupOf o)) ≤ allowance k q u g o := by
  obtain ⟨same,best⟩ := repSpec (finalState u).2.2.1.val o
  have len : (repAt (finalState u).2.2.1.val (groupOf o)).1 = o.1 := congrArg Prod.fst same
  unfold allowance guardCost
  rw [len]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have pos := hg (finalState u).2.1.val
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr best) (by unfold guardUnit; positivity)

def OrbitQuote (S : Source k q) (c : Case) (u : Trace11) (g : ℕ → ℚ) (w : Weight) : Prop :=
  (∀ i, 0 ≤ rowPrice k q u g w i) ∧
  ∀ initial ∈ powersetCard u.1.2.2.1.val (univ : Finset (Fin q)), ∀ d : Pattern,
    let o := repAt (finalState u).2.2.1.val d
    normalized k (pairDraw S.family c u (initial,o)) ≤
      allowance k q u g o * ∏ i, rowPrice k q u g w i

theorem orbit_iff (hg : ∀ f, 0 ≤ g f) :
    ScalarQuote S c u g w ↔ OrbitQuote S c u g w := by
  constructor
  · rintro ⟨nn,test⟩
    exact ⟨nn,fun initial hi d => test initial hi (repAt _ d)⟩
  · rintro ⟨nn,test⟩
    refine ⟨nn,fun initial hi o => ?_⟩
    rw [← equalDraw S c u initial (repSpec (finalState u).2.2.1.val o).1]
    exact (test initial hi (groupOf o)).trans
      (mul_le_mul_of_nonneg_right (repAllowance k q u hg o) (prod_nonneg fun i _ => nn i))

#print axioms hasWords
#print axioms repSpec
#print axioms equalShare
#print axioms equalDraw
#print axioms repAllowance
#print axioms orbit_iff
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
