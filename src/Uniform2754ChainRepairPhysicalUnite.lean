import Uniform2754ChainRepairPhysicalConserve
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

namespace Coins.Account

theorem unite {A J : Type} [DecidableEq J] [Fintype A] (P : A → Prop) (Q : A → J → Prop) (W : J → ℚ)
    (all : ∀ a,P a → Pays (Q a) W) :
    ∃ U : Finset J, (∀ j∈U,(∃ a,P a ∧ Q a j) ∧ 0≤W j) ∧
      ∀ a,P a → Pays (fun j => j∈U ∧ Q a j) W := by
  choose! S k l using fun a e => all a e
  let U := (univ.filter P).biUnion S
  refine ⟨U,?_,?_⟩
  · intro j hj
    obtain ⟨a,ha,m⟩ := mem_biUnion.mp hj
    have t := (mem_filter.mp ha).2
    exact ⟨⟨a,t,(k a t j m).1⟩,(k a t j m).2⟩
  intro a ha
  refine ⟨S a,?_,l a ha⟩
  intro j hj
  exact ⟨⟨mem_biUnion.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,ha⟩,hj⟩,(k a ha j hj).1⟩,(k a ha j hj).2⟩

theorem narrowPays {A J : Type} [DecidableEq J] {P : A → Prop} {Q : J → Prop} {f : A → ℚ}
    {g : J → ℚ} (j : A → J) (inj : Function.Injective j) (p : Pays P f)
    (h : ∀ a,P a → Q (j a)) (eq : ∀ a,g (j a)=f a) : Pays Q g := by
  obtain ⟨S,k,l⟩ := p
  refine ⟨S.image j,?_,?_⟩
  · intro i hi
    obtain ⟨a,m,rfl⟩ := mem_image.mp hi
    exact ⟨h a (k a m).1,(eq a).symm ▸ (k a m).2⟩
  rw [sum_image inj.injOn]
  simpa only [eq] using l

#print axioms unite
#print axioms narrowPays
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

