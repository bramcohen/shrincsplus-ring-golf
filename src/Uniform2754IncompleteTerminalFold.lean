import Uniform2754IncompleteTerminalPolynomial
import Uniform2754IncompleteTerminalDistribution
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
namespace Terminal
open _root_.Uniform2754.IncompleteEndFold
open _root_.Uniform2754.BlockFold (Vec foldVal)
open _root_.Uniform2754.IncompleteLaw (spec32)
abbrev State := _root_.Uniform2754.IncompleteEndFold.End
variable {r : ℕ} {p : Schedule} {F : ℕ → Vec State ℚ≥0}

def block (rho : ℕ → ℚ≥0) (v : ℕ → ℚ≥0 × ℚ≥0) (b : ℕ) (guard paid : Bool) : WordBlock :=
  ⟨28,b,guard,v,rho,tableOf spec32 v b paid⟩

theorem Prices.wordGeneral (a : Prices r p) (rho : ℕ → ℚ≥0) (b cap : ℕ) (guard : Bool)
    (T : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℚ≥0)
    (t : ∀ k n m i u, Curve r (fun e => T e k n m i u))
    (h : ∀ s, Curve r (fun e => F e s)) (s : State) :
    Curve r (fun e => wordKernel ⟨cap,b,guard,p e,rho,T e⟩ (F e) s) := by
  simp only [wordKernel]
  refine Curve.sum fun m _ => Curve.sum fun n _ => Curve.sum fun i _ =>
    Curve.sum fun h1 _ => Curve.sum fun r0 _ => Curve.sum fun r1 _ => ?_
  apply Curve.cond
  · exact ((t s.k n m i r0).mul (a.repairs rho cap b m h1 r1)).mul (h _)
  exact Curve.const _ _

theorem Prices.wordAt (a : Prices r p) (rho : ℕ → ℚ≥0) (b : ℕ) (guard paid : Bool)
    (h : ∀ s, Curve r (fun e => F e s)) (s : State) :
    Curve r (fun e => wordKernel (block rho (p e) b guard paid) (F e) s) := by
  exact a.wordGeneral (F:=F) rho b 28 guard (fun e => tableOf spec32 (p e) b paid)
    (a.table spec32 b paid) h s

theorem Prices.payAt (a : Prices r p) (h : ∀ s, Curve r (fun e => F e s)) (s : State) :
    Curve r (fun e => payKernel 28 (p e 0) (F e) s) := by
  unfold payKernel
  apply Curve.cond
  · refine Curve.sum fun k _ => Curve.sum fun u _ => ?_
    apply Curve.cond
    · exact (a.linear _ _ _ _ _).mul (h _)
    exact Curve.const _ _
  exact Curve.const _ _

def endAtCut (B : ℕ) (rho : ℕ → ℚ≥0) (v : ℕ → ℚ≥0 × ℚ≥0) : Vec State ℚ≥0 :=
  let w := block rho v
  let stages := if B = 36 then chain36 (w 4 true false) (w 0 false true)
    else chain40 (w 0 true false) 28 (v 0)
  foldVal kernel stages (guardSeed (billOf _root_.Uniform2754.IncompleteRows.fee) (v (44-B)))

theorem Prices.fold (a : Prices r p) (B : ℕ) (rho : ℕ → ℚ≥0) (s : State) :
    Curve r (fun e => endAtCut B rho (p e) s) := by
  let G := fun e => guardSeed (billOf _root_.Uniform2754.IncompleteRows.fee) (p e (44-B))
  have g : ∀ s, Curve r (fun e => G e s) := a.guardSeedAt _ _
  by_cases eq : B = 36
  · simp only [endAtCut,if_pos eq,chain36,foldVal,_root_.Uniform2754.IncompleteEndFold.kernel]
    exact a.wordAt (F:=fun e => wordKernel (block rho (p e) 4 true false) (G e))
      rho 0 false true (a.wordAt (F:=G) rho 4 true false g) s
  simp only [endAtCut,if_neg eq,chain40,foldVal,_root_.Uniform2754.IncompleteEndFold.kernel]
  exact a.payAt (F:=fun e => wordKernel (block rho (p e) 0 true false) (G e))
    (a.wordAt (F:=G) rho 0 true false g) s

#print axioms Prices.fold
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
