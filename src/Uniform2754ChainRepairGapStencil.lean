import Uniform2754ChainRepairGapConditioned
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

open Cut Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
namespace Single
variable {k : Fin 3} {n c : ℕ} {b : Fin 11} {P : Occurrence} {V : (Fin n → Status) → ℕ → ℚ}

abbrev Routes (u b : ℕ) (f : Bits 4) (g : Fin n → Status) (e : Bool) :=
  Σ d : Mask, Σ l : Labeling (needMask e d) (Fin n), Choices g u b f (role l)

def eligible (b : Fin 11) (c u : ℕ) (f : Bits 4) (g : Fin n → Status) (e : Bool)
    (y : Row (Fin n) b) (v : Routes u b.val f g e) :=
  fits c v.1 ∧ ShortMask b c v.1 (picked v.2.2) y ∧ ∀ a,admits c (picked v.2.2 a)

def menuFee (b : Fin 11) (c u : ℕ) (f : Bits 4) (V : (Fin n → Status) → ℕ → ℚ)
    (e : Bool) (g : Fin n → Status) := avg (fun y : Row (Fin n) b =>
  ∑ v ∈ univ.filter (eligible b c u f g e y),
    branchFee u b.val c g (picked v.2.2) * V g (activeChoices (picked v.2.2)).card)

def exitBill (b : Fin 11) (c u : ℕ) (V : (Fin n → Status) → ℕ → ℚ)
    (x : Coin) : Bill (Fin n) := menuFee b c u (stencil b.val (x.1 b)) V

theorem stencilEq (z : Core k) (d : Bool) (e : Bool) (g : Fin n → Status) :
    partialBill c z b V e g =
      exitBill b c (Event.width k) V (takeChanges (z.2,d)) e g := by
  rw [exitBill,corrected]
  rfl

theorem stencilFresh (u : ℕ) :
    Fresh b.val (exitBill b c u V) := by
  intro i hi x f
  have eq : b≠i := by intro e;subst i;omega
  simp only [exitBill,Function.update_of_ne eq]

theorem stencilMean (u : ℕ) (e : Bool) (g : Fin n → Status) :
    avg (fun x => exitBill b c u V x e g) =
      avg (fun f => menuFee b c u (stencil b.val f) V e g) := by
  rw [swapMean b]
  simp only [exitBill,Function.update_self,avgConst]

theorem finiteCost (hn : 0<n) (hc : c<4)
    (hp : ∀ a x,P k n a x → deepAt (4*b.val+c) k n a x)
    (nn : ∀ g h,0 ≤ V g h) (pay : Paid k n b c P V)
    (Q : Quotes (Fin n))
    (last : ∀ i j g,Limit4 b.val g →
      avg (fun f => menuFee b c (Event.width k) (stencil b.val f) V i g) ≤ Q b.val i j g)
    (step : ∀ a,a<b.val → ∀ i j g, Limit4 a g →
      avg (fun f => linear (Event.width k) a f mark4 (Q (a+1)) i j g) ≤ Q a i j g) :
    occurrenceCost P k n ≤ Load.unitCap k * normalized (Event.width k) false Q := by
  refine partialCost hn hc hp nn pay
    (U:=exitBill b c (Event.width k) V) (fun z d i g _ => (stencilEq z d i g).le)
    ⟨stencilFresh _,?_,step⟩
  intro i j g p
  rw [stencilMean]
  exact last i j g p
#print axioms finiteCost
end Single
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
