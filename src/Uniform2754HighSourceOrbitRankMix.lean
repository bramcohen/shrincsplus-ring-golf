import Uniform2754HighSourceOrbitRankNorm
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last.RankLaw
open Finset Contacts Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]

def merge (P : RankLaw X) (Q : RankLaw Y) : RankLaw (X ⊕ Y) where
  mass := Sum.elim P.mass Q.mass
  ok := by rintro (x|y); exact P.ok x; exact Q.ok y
  miss := Sum.elim P.miss Q.miss
  live := Sum.elim P.live Q.live

theorem mergeRate (P : RankLaw X) (Q : RankLaw Y) (A : WordMask) (v : Bool) :
    (P.merge Q).rate A v = P.rate A v + Q.rate A v := by
  rw [rate,Fintype.sum_sum_type]
  rfl

def mix (g : I → ℚ) (p : ∀ i,0 ≤ g i) (P : I → RankLaw X) : RankLaw (I × X) where
  mass := fun x => g x.1 * (P x.1).mass x.2
  ok := fun x => mul_nonneg (p _) ((P _).ok _)
  miss := fun x => (P x.1).miss x.2
  live := fun x => (P x.1).live x.2

theorem mixRate (g : I → ℚ) (p : ∀ i,0 ≤ g i) (P : I → RankLaw X)
    (A : WordMask) (v : Bool) :
    (mix g p P).rate A v = ∑ i,g i*(P i).rate A v := by
  rw [rate,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  rw [rate,mul_sum]
  exact sum_congr rfl (fun x _ => mul_assoc _ _ _)
#print axioms mixRate
#print axioms mergeRate
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last.RankLaw
