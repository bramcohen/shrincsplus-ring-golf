import Uniform2754ChainRepairPopulation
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


namespace Coins
theorem fixedOnly {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] {P : Prop} [Decidable P]
    (f : B → A) (h : ¬P) :
    (if P then univ else univ.filter fun x : A × B => x.1=f x.2).card ≤ Fintype.card B := by
  rw [if_neg h,←card_univ]
  refine card_le_card_of_injOn Prod.snd (fun _ _ => mem_univ _) ?_
  intro x hx y hy e
  exact Prod.ext ((mem_filter.mp hx).2.trans ((congrArg f e).trans (mem_filter.mp hy).2.symm)) e

theorem offPool {U : Finset (Fin n)} {i : Fin n} (l : i∉U) {S : Finset Seed} (sub : S⊆pool B U i) :
    (S.card:ℚ)≤2^46 := by
  have e : (pool B U i).card ≤ Fintype.card Tape :=
    fixedOnly (fun t => backward t B (siteAt 0)) l
  have b : Fintype.card Tape=2^46 := by simp only [Tape,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
  exact_mod_cast (card_le_card sub).trans (e.trans b.le)
#print axioms offPool
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

