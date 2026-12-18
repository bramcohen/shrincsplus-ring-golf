import Uniform2754ChainRepairRerank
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
def wholeMean (S : Fin n → Finset Seed) (f : Round n → ℚ) :=
  avg (fun v => avg (fun t => ∑ x∈Fintype.piFinset S,f (v,t,x)))

theorem renewGeneral {V T X Y : Type} [Fintype V] [Fintype T] [Fintype Y] [Nonempty Y]
    (S : Finset X) (f : V × T × X → ℚ) (p : (V × T × X) × Y → (V × T × X) × Y)
    (e : Function.Involutive p) (m : ∀ v t,∀ x∈S,∀ b,(p ((v,t,x),b)).1.2.2∈S) :
    avg (fun v => avg (fun t => ∑ x∈S,f (v,t,x))) =
    avg (fun b => avg (fun v => avg (fun t => ∑ x∈S,f (p ((v,t,x),b)).1))) := by
  let D : Finset (V × T × X) := univ ×ˢ (univ ×ˢ S)
  have u (z : V × T × X) (h : z∈D) (b : Y) : (p (z,b)).1∈D :=
    mem_product.mpr ⟨mem_univ _,mem_product.mpr ⟨mem_univ _,
      m _ _ _ (mem_product.mp (mem_product.mp h).2).2 _⟩⟩
  have v := exchange D f p e u
  simp only [D,sum_product,avg] at v
  simp only [avg,←sum_div]
  rw [v]
  ring

theorem renewed {S : Fin n → Finset Seed} (h : ∀ i,stable (S i)) (f : Round n → ℚ) :
    wholeMean S f = avg (fun b : Bonus n => wholeMean S (fun z => f (flip (z,b)).1)) := by
  refine renewGeneral (Fintype.piFinset S) f flip reverse ?_
  intro v t x u b
  exact Fintype.mem_piFinset.mpr fun i => h i _ (Fintype.mem_piFinset.mp u i) _
#print axioms renewed
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

