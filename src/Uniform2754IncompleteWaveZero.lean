import Uniform2754IncompleteTerminalChainBill
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace EarlyCut
open _root_.Uniform2754.IncompleteEndFold
open _root_.Uniform2754.IncompleteWord (Law)
open _root_.Uniform2754.IncompleteLaw (spec32)
open Terminal (block)
set_option maxHeartbeats 260000
abbrev Price := ℕ → ℚ≥0 × ℚ≥0
variable {v w : Price}

theorem distZero (p : ℕ → ℚ≥0) (fee : ℚ≥0) (a b c : Law) (k n m i : ℕ) :
    endDist p fee a b k n m i 0 = endDist p fee a c k n m i 0 := by
  induction n generalizing m i with
  | zero => rfl
  | succ n ih =>
    simp only [endDist,mpush,lt_self_iff_false,if_false,add_zero]
    rw [show (fun m i => endDist p fee a b k n m i 0) =
        (fun m i => endDist p fee a c k n m i 0) from funext fun m => funext (ih m)]

theorem tableZero (eq : ∀ i, (v i).1 = (w i).1) (b k n m i : ℕ) :
    tableOf spec32 v b false k n m i 0 = tableOf spec32 w b false k n m i 0 := by
  unfold tableOf
  simp only [eq]
  apply sum_congr rfl
  intro j _
  apply distZero

theorem spotZero (eq : ∀ i, (v i).1 = (w i).1) (rho : ℕ → ℚ≥0) (b h : ℕ) :
    spot rho v 28 b h 0 = spot rho w 28 b h 0 := by
  simp only [spot,lin,pow_zero,eq]

theorem mulZero {f g x y : _root_.Uniform2754.IncompleteEndFold.Poly}
    (a : ∀ i, f i 0 = g i 0) (b : ∀ i, x i 0 = y i 0) (h : ℕ) :
    pmul f x h 0 = pmul g y h 0 := by
  simp only [pmul,Nat.zero_add,sum_range_one,Nat.sub_zero,a,b]

theorem foldRel {X : Type} (R : X → X → Prop) (f g : ℕ → X → X)
    (h : ∀ j a b, R a b → R (f j a) (g j b)) (z : X) (hz : R z z) (l : List ℕ) :
    R (l.foldr f z) (l.foldr g z) := by
  induction l with
  | nil => exact hz
  | cons i l ih => exact h i _ _ ih

def samePlain (x y : _root_.Uniform2754.IncompleteEndFold.Poly) := ∀ i, x i 0 = y i 0

theorem foldZero (eq : ∀ i, (v i).1 = (w i).1) (rho : ℕ → ℚ≥0) (b : ℕ) (l : List ℕ) :
    samePlain (l.foldr (fun j acc => pmul (spot rho v 28 (b+j+1)) acc) pone)
      (l.foldr (fun j acc => pmul (spot rho w 28 (b+j+1)) acc) pone) :=
  foldRel samePlain (fun j acc => pmul (spot rho v 28 (b+j+1)) acc)
    (fun j acc => pmul (spot rho w 28 (b+j+1)) acc)
    (fun j _ _ ih => mulZero (spotZero eq rho (b+j+1)) ih) pone (fun _ => rfl) l

theorem repairZero (eq : ∀ i, (v i).1 = (w i).1) (rho : ℕ → ℚ≥0) (b m h : ℕ) :
    repair rho v 28 b m h 0 = repair rho w 28 b m h 0 :=
  foldZero eq rho b ((List.range 4).filter fun j => m.testBit j) h

theorem kernelZero (eq : ∀ i, (v i).1 = (w i).1) (rho : ℕ → ℚ≥0) (b : ℕ) (g : Bool)
    (F G : Terminal.FoldState → ℚ≥0) (same : ∀ k h, F ⟨k,h,0⟩ = G ⟨k,h,0⟩) (k h : ℕ) :
    wordKernel (block rho v b g false) F ⟨k,h,0⟩ =
      wordKernel (block rho w b g false) G ⟨k,h,0⟩ := by
  simp only [wordKernel,block,Nat.zero_add,sum_range_one,Nat.sub_zero,tableZero eq,
    repairZero eq,same]

#print axioms kernelZero
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
