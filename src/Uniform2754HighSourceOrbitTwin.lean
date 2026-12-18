import Uniform2754HighSourceOrbitSite
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.Twin
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 17000

variable {n : ℕ} (k : Fin 3) (i : ℕ) (hn : 3≤n) (hi : i<44) (y : Ticket)
    {J : Type} [Fintype J] (R : J → Part k i y n)

structure Producer where
  fees : ∀ j,streams k i y (R j)
  nn : ∀ j x v z a d s e g l b,0 ≤ fees j x v z a d s e g l b
  weight : ∀ j x, combine k i y (R j).u (R j).C ((R j).D x false) ((R j).D x true) =
    combine k i y (R j).u (R j).C
      (blend k i y (R j).u (R j).C (fees j x false))
      (blend k i y (R j).u (R j).C (fees j x true))
  supply : ∀ x s b v z,0 < detached k i hn hi y s (fixedCut k i hi y s) x b v z →
    ∃ F : J → Parts,
      detached k i hn hi y s (fixedCut k i hi y s) x b v z ≤
        ∑ j,partialSum k i y (R j) (F j) ∧
      ∀ j,availableRoutes s k y i (R j).u (R j).C (fees j x v z) x b (F j)

theorem producerCover (P : Producer k i hn hi y R) :
    ∀ x s b v,transfer k i hn hi y s (fixedCut k i hi y s) x b v ≤
    ∑ j,invoices (R j).u (R j).C (blend k i y (R j).u (R j).C (P.fees j x v)) x s b := by
  intro x s b v
  unfold transfer
  simp_rw [←blendEq]
  rw [←avgSeries]
  apply avgMono
  intro z
  by_cases h : 0 < detached k i hn hi y s (fixedCut k i hi y s) x b v z
  · obtain ⟨F,m,q⟩ := P.supply x s b v z h
    apply m.trans
    apply sum_le_sum
    intro j _
    unfold partialSum invoices
    apply sum_le_sum
    intro a ha
    apply sum_le_sum
    intro d hd
    apply sum_le_sum
    intro e he
    rw [mem_range] at ha hd
    have w := List.mem_toFinset.mp he
    apply requestBound _ w _ _ _ (fun g l => P.nn j x v z a d s e g l b)
    by_cases p : 0 < F j a d e
    · obtain ⟨o,rfl,c,u⟩ := q j a d (by omega) e w p
      exact detachedCover k i hn hi y s x b v z o _ _ _ h c u
    exact Or.inl (le_of_not_gt p)
  exact (le_of_not_gt h).trans (sum_nonneg fun j _ => sum_nonneg fun a _ =>
    sum_nonneg fun d _ => sum_nonneg fun e _ =>
      requestNN _ _ x b (fun g l => P.nn j x v z a d s e g l b))

theorem gather (P : Producer k i hn hi y R) (x : Bucket 3) :
    collect (floor k i) (fun s => avg (pairCost k i hn hi y s (fixedCut k i hi y s) x)) ≤
      ∑ j,row k i y (R j) x := by
  have bound (s) : avg (pairCost k i hn hi y s (fixedCut k i hi y s) x) ≤
      ∑ j,avg (subtotal k i y (R j) x s) := by
    rw [←avgSeries]
    apply avgMono
    intro b
    unfold subtotal pairCost
    simp_rw [←invoiceAdd,P.weight,invoiceAdd]
    rw [sum_add_distrib]
    exact add_le_add (producerCover k i hn hi y R P x s b false)
      (producerCover k i hn hi y R P x s b true)
  unfold row collect
  simp_rw [Part.age]
  by_cases a : floor k i=0
  · simp only [a,if_true,sum_add_distrib]
    exact add_le_add (bound .full) (add_le_add (bound .left) (bound .right))
  simp only [if_neg a,add_zero]
  exact bound .full

theorem groupScore (early : i<8) (P : Producer k i hn hi y R) :
    (n.descFactorial 3:ℚ)*avg (folded k i hn hi y) ≤
      ∑ j,score (R j).u (R j).p (R j).grid := by
  have w := avgMono (gather k i hn hi y R P)
  rw [avgSeries] at w
  have m : avg (folded k i hn hi y) ≤
      avg (fun x => collect (floor k i) (fun s => avg (pairCost k i hn hi y s (fixedCut k i hi y s) x))) := by
    unfold collect
    by_cases a : floor k i=0
    · simp only [a,if_true]
      rw [avgPlus,avgPlus,pairAvg,pairAvg,pairAvg]
      unfold folded collect marginal
      simp only [if_true]
      exact le_of_eq (by rw [avgPlus,avgPlus])
    simp only [if_neg a,add_zero]
    rw [pairAvg]
    exact avgMono fun x => fullOnly k i hn hi y x a
  refine (mul_le_mul_of_nonneg_left (m.trans w) (by positivity : (0:ℚ)≤n.descFactorial 3)).trans ?_
  rw [mul_sum]
  exact sum_le_sum fun j _ => rowScore k i hn y early (R j)

end
noncomputable section
variable {n : ℕ} (k : Fin 3) (i : ℕ) (hn : 3≤n) (hi : i<44)
    {J : Type} [Fintype J] (R : ∀ y,J → Part k i y n)

theorem rowsSelected {h : ℕ} (hh : h≤11) (lo : 2≤h) (early : i<8)
    (cover : ∀ y,Producer k i hn hi y (R y)) :
    occurrenceCost (selectedThree i h hh) k n ≤ Load.unitCap k *
      avg (fun y => ∑ j,score (R y j).u (R y j).p (R y j).grid) := by
  apply le_trans (physicalThree k i hn hi hh lo)
  exact mul_le_mul_of_nonneg_left
    (avgMono fun y => groupScore k i hn hi y (R y) early (cover y)) (Load.capPos k)

theorem dualScore {h : ℕ} (hh : h≤11) (lo : 2≤h) (early : i<8)
    (P : ∀ y,Producer k i hn hi y (R y))
    (U : J → Joint.Query) (L : J → List Rolling.Step) (H c : J → ℕ)
    (sameU : ∀ y j,(R y j).u=U j)
    (sameG : ∀ y j,(R y j).grid=dualGrid (L j) (H j) (c j))
    (ok : ∀ j,(U j).grant.ok)
    (p : J → ℕ → ℚ) (ceil : ∀ j f,avg (fun y => (R y j).p f) ≤ p j f) :
    occurrenceCost (selectedThree i h hh) k n ≤
      Load.unitCap k * ∑ j,score (U j) (p j) (dualGrid (L j) (H j) (c j)) := by
  refine (rowsSelected k i hn hi R hh lo early
    P).trans ?_
  apply mul_le_mul_of_nonneg_left _ (Load.capPos k)
  rw [avgSeries]
  apply sum_le_sum
  intro j _
  simp_rw [sameU,sameG]
  rw [meanScore]
  apply scoreMono (U j) (ok j) _ (dualValid (L j) (H j) (c j)) (ceil j) (fun _ _ _ _ _ => le_rfl)
  intro f
  rw [←avgConst (A:=Ticket) 0]
  exact avgMono (fun y => (R y j).nn f)
#print axioms dualScore
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.Twin
