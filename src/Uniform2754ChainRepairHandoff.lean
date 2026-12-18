import Uniform2754ChainRepairUniform
import Uniform2754ChainRepairSingle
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
open PhysicalRanks Paired
variable {D : Finset Seed} {M : ℚ} {r : Run}
theorem centerOffer (u : Sparse play blank D 36 M) (entry : ∀ x∈D,(play x).site 36=w.site 36) :
    Flex.Input play w D .centered (fun e => if e then 2^46 else M) := by
  have lo := sparseNonneg play u
  have easy := uniformInput (D:=D) (w:=w) (g:=.centered) (Or.inr rfl)
    (fun x j => iff_of_true (entry x j) rfl)
  refine ⟨Or.inr rfl,?_,easy.start,?_,easy.guard,easy.marks⟩
  · intro b;cases b <;> simp [lo]
  intro r v c
  by_cases e : r.toll=1
  · simpa only [e,decide_true,if_true,crude,true_or] using easy.runs r v c
  have nz : r≠.dark := by rintro rfl;contradiction
  have f : r.first8=0 := by cases r <;> simp [Run.toll,Run.first8] at e nz ⊢
  have p : Sparse play blank D (36+r.first8) M := by rwa [f,Nat.add_zero]
  simp only [e,decide_false,Bool.false_eq_true,if_false,bits8,div_mul_eq_mul_div,one_mul]
  exact longPrice v nz p (filter_subset _ _) (w:=w) (fun _ m => (mem_filter.mp m).2)

def markedFee (s : ℕ) (t : Wide.Ticket) (M : ℚ) (b : Bool) : ℚ :=
  if b then M*tenth (s+t.d.val) t.j t.n else (options 8 t.j t.n).card*M

theorem markOffer {t : Wide.Ticket} (l : 26 ≤ s) 
    (u : Club play w D (s+t.d.val) t.j M)
    (e : ∀ x∈D,t.keeps s (play x) w) :
    Flex.Input play w D .pending (markedFee s t M) :=
  Single.input (n:=t.n) ⟨u,e⟩ (by omega)

theorem markAgain {x y : Wide.Ticket} {S : Finset Seed}
    (u : Club play w D (28+x.d.val) x.j M) (kept : ∀ a∈D,x.keeps 28 (play a) w) (sub : S⊆D)
    (e : ∀ a∈S,y.keeps 32 (play a) w) :
    Club play w S (32+y.d.val) y.j (markedFee 28 x M true) :=
  Single.cross (n:=x.n) ⟨u,kept⟩ (k:=32+y.d.val) (q:=y.n) (by omega) (by omega) y.small sub e
#print axioms centerOffer
#print axioms markAgain
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

