import Uniform2754ChainRepairSequence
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
theorem exchange {X Y : Type} [Fintype Y] [Nonempty Y] (S : Finset X)
    (f : X → ℚ) (p : X × Y → X × Y) (e : Function.Involutive p)
    (m : ∀ x∈S,∀ y,(p (x,y)).1 ∈ S) :
    ∑ x∈S,f x = avg (fun y => ∑ x∈S,f (p (x,y)).1) := by
  have inv {x : X × Y} (h : x∈S ×ˢ univ) : p x ∈ S ×ˢ univ :=
    mem_product.mpr ⟨m _ (mem_product.mp h).1 _,mem_univ _⟩
  have swap : ∑ x∈S ×ˢ (univ:Finset Y), f x.1 =
      ∑ x∈S ×ˢ (univ:Finset Y),f (p x).1 := by
    refine sum_bij (fun x _ => p x) (fun _ h => inv h) (fun _ _ _ _ eq => e.injective eq)
      (fun x h => ⟨p x,inv h,e x⟩) (fun x _ => ?_)
    rw [e]
  rw [←avgConst (A:=Y) (∑ x∈S,f x)]
  unfold avg
  congr 1
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  simpa only [sum_product] using swap

theorem exchangeProduct {I X Y : Type} [DecidableEq I] [Fintype I] [Fintype Y] [Nonempty Y]
    (S : I → Finset X) (f : (I → X) → ℚ) (p : X × Y → X × Y) (e : Function.Involutive p)
    (m : ∀ i,∀ x∈S i,∀ y,(p (x,y)).1 ∈ S i) :
    ∑ x∈Fintype.piFinset S,f x =
      avg (fun y : I → Y => ∑ x∈Fintype.piFinset S,f (fun i => (p (x i,y i)).1)) := by
  let g : (I → X) × (I → Y) → (I → X) × (I → Y) :=
    fun z => (fun i => (p (z.1 i,z.2 i)).1,fun i => (p (z.1 i,z.2 i)).2)
  refine exchange _ _ g ?_ ?_
  · rintro ⟨x,y⟩
    exact Prod.ext (funext fun i => congrArg Prod.fst (e (x i,y i)))
      (funext fun i => congrArg Prod.snd (e (x i,y i)))
  intro x a y
  exact Fintype.mem_piFinset.mpr fun i => m i _ (Fintype.mem_piFinset.mp a i) _
#print axioms exchangeProduct
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

