import Uniform2754HighSourceOrbitWitness
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
open Finset Contacts Batch Twin
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 19000
set_option linter.constructorNameAsVariable false
variable {n : ℕ} (k : Fin 3) (i : ℕ) (hn : 3≤n) (hi : i<44)
    {J : Type} [Fintype J] (W : ∀ y,J → LateBook k i y n)

theorem doubledQuote {h : ℕ} (hh : h≤11) (lo : 2≤h) (early : i<8)
    (live : ∀ y,witness k i y hn hi (W y))
    (U : J → Joint.Query) (L : J → List Rolling.Step) (H c : J → ℕ)
    (sameU : ∀ y j,(W y j).u=U j)
    (sameC : ∀ y j,(W y j).c=c j)
    (sameG : ∀ y j,(W y j).grid=dualGrid (L j) (H j) (c j))
    (ok : ∀ j,(U j).grant.ok)
    (p : J → ℕ → ℚ) (ceil : ∀ j f,avg (fun y => quote k i y n (c j) f) ≤ p j f) :
    occurrenceCost (selectedThree i h hh) k n ≤
      2*(Load.unitCap k * ∑ j,score (U j) (p j) (dualGrid (L j) (H j) (c j))) := by
  have b := Twin.dualScore k i hn hi (fun y j => latePackage k i y (W y j) early)
    hh lo early (fun y => lateAssemble k i y hn hi (W y) early
     (fromWitness k i y hn hi (W y) early (live y))) U L H c sameU sameG ok
     (fun j f => 2*p j f) (by
       intro j f
       change avg (fun y => 2*quote k i y n (W y j).c f) ≤ 2*p j f
       simp_rw [sameC,avgMultiple]
       exact mul_le_mul_of_nonneg_left (ceil j f) (by norm_num))
  refine b.trans (le_of_eq ?_)
  rw [mul_left_comm (2:ℚ)]
  apply congrArg (Load.unitCap k * ·)
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  unfold score
  rw [mul_sum]
  exact sum_congr rfl fun f _ => mul_assoc _ _ _
#print axioms doubledQuote
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
