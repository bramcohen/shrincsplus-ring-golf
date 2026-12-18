import Uniform2754HighSourceOrbitCenterTail
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.Capped
open Finset Contacts Batch PriorMask.Last
open _root_.Alias29.Digest (Ticket)
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 17000

variable {n : ℕ} (k : Fin 3) (i m : ℕ) (hn : 3≤n) (hi : i<44) (y : Ticket)
    {J : Type} [Fintype J] (R : J → Part k i y n)

structure Producer where
  fees : ∀ j,streams k i y (R j)
  nn : ∀ j x v z a d s e g l b,0 ≤ fees j x v z a d s e g l b
  weight : ∀ j x, combine k i y (R j).u (R j).C ((R j).D x false) ((R j).D x true) =
    combine k i y (R j).u (R j).C
      (blend k i y (R j).u (R j).C (fees j x false))
      (blend k i y (R j).u (R j).C (fees j x true))
  supply : ∀ x s b v z,¬many k y (n-3) m (orbitLeftover b) → 0 < detached k i hn hi y s (fixedCut k i hi y s) x b v z →
    ∃ F : J → Parts,
      detached k i hn hi y s (fixedCut k i hi y s) x b v z ≤
        ∑ j,partialSum k i y (R j) (F j) ∧
      ∀ j,availableRoutes s k y i (R j).u (R j).C (fees j x v z) x b (F j)

theorem producerCover (P : Producer k i m hn hi y R) :
    ∀ x s b v,transfer k i hn hi y s (fixedCut k i hi y s) x b v ≤
    PriorMask.Last.spill k y n m i s x b + ∑ j,invoices (R j).u (R j).C (blend k i y (R j).u (R j).C (P.fees j x v)) x s b := by
  intro x s b v
  unfold transfer
  simp_rw [←blendEq]
  rw [←avgSeries,←avgConst (A:=Ticket) (PriorMask.Last.spill k y n m i s x b),←avgPlus]
  apply avgMono
  intro z
  have nn : 0≤PriorMask.Last.spill k y n m i s x b := mul_nonneg (indPos _) (indPos _)
  by_cases h : 0 < detached k i hn hi y s (fixedCut k i hi y s) x b v z
  · by_cases tail : many k y (n-3) m (orbitLeftover b)
    · have p : PriorMask.Last.charged k y i s x :=
        (detachedWitnessed k i hn hi y s (fixedCut k i hi y s) x b v z h).1
      have le : detached k i hn hi y s (fixedCut k i hi y s) x b v z ≤ 1 := by
        unfold detached Masks.ind
        dsimp only
        split_ifs <;> norm_num
      apply le.trans
      rw [show PriorMask.Last.spill k y n m i s x b=1 by simp [PriorMask.Last.spill,Masks.ind,p,tail]]
      exact le_add_of_nonneg_right (sum_nonneg fun j _ => sum_nonneg fun a _ =>
        sum_nonneg fun d _ => sum_nonneg fun e _ =>
          requestNN _ _ x b (fun g l => P.nn j x v z a d s e g l b))
    refine le_trans ?_ (le_add_of_nonneg_left nn)
    obtain ⟨F,m,q⟩ := P.supply x s b v z tail h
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
  exact (le_of_not_gt h).trans (add_nonneg nn (sum_nonneg fun j _ => sum_nonneg fun a _ =>
    sum_nonneg fun d _ => sum_nonneg fun e _ =>
      requestNN _ _ x b (fun g l => P.nn j x v z a d s e g l b)))

def extra (n : ℕ) (x : Bucket 3) (s : Shape) := 2*avg (PriorMask.Last.spill k y n m i s x)

theorem gather (P : Producer k i m hn hi y R) (x : Bucket 3) :
    collect (floor k i) (fun s => avg (pairCost k i hn hi y s (fixedCut k i hi y s) x)) ≤
      (extra k i m y n x .full + (extra k i m y n x .left + extra k i m y n x .right)) + ∑ j,row k i y (R j) x := by
  have bound (s) : avg (pairCost k i hn hi y s (fixedCut k i hi y s) x) ≤
      extra k i m y n x s + ∑ j,avg (subtotal k i y (R j) x s) := by
    rw [extra,two_mul,←avgPlus,←avgSeries,←avgPlus]
    apply avgMono
    intro b
    unfold subtotal pairCost
    simp_rw [←invoiceAdd,P.weight,invoiceAdd]
    rw [sum_add_distrib]
    rw [add_add_add_comm]
    exact add_le_add (producerCover k i m hn hi y R P x s b false)
      (producerCover k i m hn hi y R P x s b true)
  unfold row collect
  simp_rw [Part.age]
  by_cases a : floor k i=0
  · simp only [a,if_true,sum_add_distrib]
    linarith only [bound .full,bound .left,bound .right]
  simp only [if_neg a,add_zero]
  have pos (s : Shape) : 0≤extra k i m y n x s :=
    mul_nonneg (by norm_num) (div_nonneg (sum_nonneg fun _ _ => mul_nonneg (indPos _) (indPos _)) (by positivity))
  linarith only [bound .full,pos .left,pos .right]

def cutoff (n m : ℕ) := (n.descFactorial 3:ℚ)*(3*((1:ℚ)/2048)^3*centerTail (n-3) m)

theorem groupScore (early : i<8) (P : Producer k i m hn hi y R) :
    (n.descFactorial 3:ℚ)*avg (folded k i hn hi y) ≤
      cutoff n m + ∑ j,score (R j).u (R j).p (R j).grid := by
  have w := avgMono (gather k i m hn hi y R P)
  rw [avgPlus,avgSeries,avgPlus,avgPlus] at w
  have extraBound (s : Shape) : avg (fun x => extra k i m y n x s) ≤
      ((1:ℚ)/2048)^3 * centerTail (n-3) m := by
    simp only [extra,avgMultiple]
    exact spillCost k y n m i s early
  have fold : avg (folded k i hn hi y) ≤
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
  refine (mul_le_mul_of_nonneg_left (fold.trans w) (by positivity : (0:ℚ)≤n.descFactorial 3)).trans ?_
  rw [mul_add,mul_sum]
  apply add_le_add
  · unfold cutoff
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith only [extraBound .full,extraBound .left,extraBound .right]
  exact sum_le_sum fun j _ => rowScore k i hn y early (R j)

end
noncomputable section
variable {n : ℕ} (k : Fin 3) (i m : ℕ) (hn : 3≤n) (hi : i<44)
    {J : Type} [Fintype J] (R : ∀ y,J → Part k i y n)

theorem rowsSelected {h : ℕ} (hh : h≤11) (lo : 2≤h) (early : i<8)
    (cover : ∀ y,Producer k i m hn hi y (R y)) :
    occurrenceCost (selectedThree i h hh) k n ≤ Load.unitCap k *
      avg (fun y => cutoff n m + ∑ j,score (R y j).u (R y j).p (R y j).grid) := by
  apply le_trans (physicalThree k i hn hi hh lo)
  exact mul_le_mul_of_nonneg_left
    (avgMono fun y => groupScore k i m hn hi y (R y) early (cover y)) (Load.capPos k)

theorem dualScore {h : ℕ} (hh : h≤11) (lo : 2≤h) (early : i<8)
    (P : ∀ y,Producer k i m hn hi y (R y))
    (U : J → Joint.Query) (L : J → List Rolling.Step) (H c : J → ℕ)
    (sameU : ∀ y j,(R y j).u=U j)
    (sameG : ∀ y j,(R y j).grid=dualGrid (L j) (H j) (c j))
    (ok : ∀ j,(U j).grant.ok)
    (p : J → ℕ → ℚ) (ceil : ∀ j f,avg (fun y => (R y j).p f) ≤ p j f) :
    occurrenceCost (selectedThree i h hh) k n ≤
      Load.unitCap k * (cutoff n m + ∑ j,score (U j) (p j) (dualGrid (L j) (H j) (c j))) := by
  refine (rowsSelected k i m hn hi R hh lo early
    P).trans ?_
  apply mul_le_mul_of_nonneg_left _ (Load.capPos k)
  rw [avgPlus,avgConst,avgSeries]
  apply add_le_add le_rfl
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
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.Capped
