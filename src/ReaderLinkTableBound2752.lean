import ReaderLinkExterior2752

/-! ReaderLinkTableBound2752. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.LinkReadout
open ShrincsGolf Finset
open Uniform2754.Menu (Answer)
open Short2755.Windows (floorQ)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 10000
set_option maxRecDepth 16000

variable {N : ℕ}

open _root_.Alias29.U2752.Coupled (Cells Adaptive dest dest_at exchange sum_transfer)
variable {F : Finset Query}

namespace TableTrace
variable (A : TableTrace F N) (R : Records)

def read (x : CellTable F) (i : Fin N) (q : Query) (v : BitVec 256) :=
  ∃ c : Cells F, A.ask x i = some c ∧ c.val = q ∧ x c = v

def bad (x : CellTable F) := R.Exception (A.read x)

theorem charged (T : CellTable F) (d : Tp N) (hit : A.bad R (dest A.adaptive T d)) :
    (fromAdaptive R.rule A.adaptive).Inversion R.two R.three (words N d) := by
  refine R.exception_cover _ _ rfl rfl _ ?_ hit
  rintro i q v ⟨c,req,rfl,rfl⟩
  rw [A.replay] at req
  have h : A.adaptive.k d i = some c.val := by simp [adaptive,req]
  exact ⟨h,congrArg BitVec.toFin (dest_at A.adaptive T d h c.property).symm⟩

theorem auxiliary (cap : N ≤ 2^127) (T : CellTable F) :
    (∑ d : Tp N, ind (A.bad R (dest A.adaptive T d))) ≤
      (Fintype.card (Tp N) : ℚ) * (6 * (N : ℚ) * floorQ^2) := by
  let L := fun d => A.bad R (dest A.adaptive T d)
  let p := (fromAdaptive R.rule A.adaptive).path R.two R.three L (A.charged R T)
  exact tape_linked_sum cap L p.nonterm p.pairEvent p.cover p.nonterm_bound p.pair_bound

theorem table_bound (cap : N ≤ 2^127) :
    (∑ x : CellTable F, ind (A.bad R x)) ≤
      (Fintype.card (CellTable F) : ℚ) * (6 * (N : ℚ) * floorQ^2) := by
  have pos : 0 < (Fintype.card (Tp N) : ℚ) := by
    exact_mod_cast (Fintype.card_pos (α := Tp N))
  apply le_of_mul_le_mul_left _ pos
  let f := fun z : CellTable F × Tp N => ind (A.bad R z.1)
  calc
    _ = ∑ z, f z := by
      simp only [f, Fintype.sum_prod_type, sum_const, card_univ, nsmul_eq_mul, mul_sum]
    _ = ∑ z, f (exchange A.adaptive z) := (sum_transfer A.adaptive f).symm
    _ = ∑ T : CellTable F, ∑ d : Tp N, ind (A.bad R (dest A.adaptive T d)) := by
      exact Fintype.sum_prod_type (fun z => f (exchange A.adaptive z))
    _ ≤ ∑ _T : CellTable F, (Fintype.card (Tp N) : ℚ) * (6 * (N : ℚ) * floorQ^2) :=
      sum_le_sum fun T _ => A.auxiliary R cap T
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul,mul_left_comm]

#print axioms charged
#print axioms auxiliary
#print axioms table_bound
end TableTrace
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.LinkReadout
