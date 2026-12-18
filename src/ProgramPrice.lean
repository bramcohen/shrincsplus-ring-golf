import SevenMix
import AliasPaid
namespace Short2755.Primary.Trio.Track
open ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootIndividual
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open _root_.Short2755.Primary.Trio.Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000
attribute [local instance] records population
attribute [local irreducible] edge Joint.read wire lowPos lastBit roll truncated token priceOne

theorem recorded (x : Phys) (seven : Bool) (target : ordinaryTarget x seven) (r : Record x) :
    law r ≤ priceOne x (source r) seven := by
  have t := singlePaid x (source r) seven target
  have eq : token x (source r) = r := by rw [token];exact Subtype.ext (reproduces r)
  rwa [eq] at t

variable (i : Fin 31) (x : Phys) (last : ℕ → Curve) (seven : Bool)
def programBill :=
  ∑ a : attainable i x, price i x last ((labels i x).symm a) *
    ∏ j, priceOne x (source ((labels i x).symm a j)) seven

theorem programPaid (target : ordinaryTarget x seven) :
    exactBill i x last ≤ programBill i x last seven := by
  rw [scriptSum,programBill]
  apply sum_le_sum
  intro a _
  apply mul_le_mul_of_nonneg_left _ (le_max_left _ _)
  exact prod_le_prod (fun _ _ => lawNN _) (fun _ _ => recorded x seven target _)

theorem directPrograms (hi : layer i=0) (target : ordinaryTarget x seven) :
    umean (Fin (load i) → Path) (value i x last) ≤ programBill i x last seven :=
  (exactAverage _ _ _ hi).trans (programPaid _ _ _ _ target)
theorem targets (h : ¬Trio.exceptional x) (ok : seven=true → ¬Joint.internal x) :
    ordinaryTarget x seven := by
  let b := Whole2049.bit (draw x) (code 16 13) 1
  have hb : b < 2 := Nat.mod_lt _ (by decide)
  have a : wanted x = (seam x+b)%2049 := by
    rw [seam,Nat.mod_add_mod,wanted,lowPos]; rfl
  have c : other x = (seam x+(1-b))%2049 := by
    rw [seam,Nat.mod_add_mod,other]; rfl
  have z := splitChild x h
  rw [ordinaryTarget,a,c]
  refine ⟨by omega,by omega,?_⟩
  intro t
  have u := ok t
  exact ⟨(split7 x h u ⟨b,hb⟩).2.2,(split7 x h u ⟨1-b,by omega⟩).2.2⟩

theorem branchPaid (h : ¬Trio.exceptional x) :
    exactBill i x last ≤ programBill i x last (decide (¬Joint.internal x)) :=
  programPaid _ _ _ _ (targets x _ h (fun t => of_decide_eq_true t))
#print axioms branchPaid
#print axioms programPaid
#print axioms directPrograms
end
end Short2755.Primary.Trio.Track
