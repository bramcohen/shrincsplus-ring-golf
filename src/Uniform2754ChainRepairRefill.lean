import Uniform2754ChainRepairRerank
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
end Coins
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


namespace Coins
variable {x : Fin n → Seed} {v : DrawRanks n} {t : Tape} {b : Bonus n} {q z : ℕ}
    {A : Finset (Fin n)} {Y : Wide.Repair.Offer (Fin n)}
theorem freshChoice (low : s≤32) (high : B≤44)
    (u : block q z s (refresh v b) (play ∘ shifts b x) (goal B (shift b t)) A Y) :
    ∃ r∈menu q z s v A Y,(∀ i,gate (goal B t) s A Y r i (x i)) ∧
    central (play ∘ shifts b x) (goal B (shift b t)) s A=first r ∧
    central (play ∘ shifts b x) (goal B (shift b t)) (s+4) A=final r := by
  obtain ⟨r,m,g,e⟩ := classifyBlock u
  rw [menuRefresh] at m
  exact ⟨r,m,fun i => (same44.test low (sameSeed (x i) (fstBits (b.2 i)))
    (sameGoal t (fstBits b.1) high)).mp (g i),e⟩

def retest (q z B : ℕ) (v : DrawRanks n) (t : Tape) (b : Bonus n) (c : Roles n) (x : Fin n → Seed) :=
  c.Tests q z B (refresh v b) (goal B (shift b t)) (play ∘ shifts b x)

theorem avgSwap {I J : Type} [Fintype I] [Fintype J] (f : I → J → ℚ) :
    avg (fun i => avg (f i))=avg (fun j => avg (fun i => f i j)) := by
  simp only [avg,←sum_div]
  rw [sum_comm];ring

theorem renewTests (q z B : ℕ) (U : Finset (Fin n)) (c : Roles n) (h : B≤44) :
    avg (fun v => avg (fun t => ((batches q z B U v t c).card:ℚ))) =
    avg (fun v => avg (fun t => avg (fun b : Bonus n =>
      ∑ x∈Fintype.piFinset (pool B U),Masks.ind (retest q z B v t b c x)))) := by
  let f : Round n → ℚ := fun z' => Masks.ind
    (c.Tests q z B z'.1 (goal B z'.2.1) (play ∘ z'.2.2))
  calc
    _ = wholeMean (pool B U) f := by simp only [wholeMean,f,Masks.ind,sum_boole,batches]
    _ = _ := by
      rw [renewed (fun i => poolStable U i h)]
      unfold wholeMean
      rw [avgSwap]
      exact congrArg avg (funext fun _ => avgSwap _)
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
