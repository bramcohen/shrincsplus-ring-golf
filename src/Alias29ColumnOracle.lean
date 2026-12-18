import Alias29ColumnMiss
import Alias29ColumnExchange
namespace Alias29.Shortage
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp
open Short2755.Primary.RootGame.Alias29.External.Experiment
open ShrincsGolfCandidate.CodeW Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 750000
set_option maxRecDepth 14000
set_option exponentiation.threshold 10000

def Address : Shp → Type
  | tip _ => Empty
  | join _ _ l r => (Address l ⊕ Inp Node l) ⊕ (Address r ⊕ Inp Node r)
instance addrFin : ∀ s, Fintype (Address s)
  | tip _ => inferInstanceAs (Fintype Empty)
  | join _ _ l r =>
    letI := addrFin l
    letI := addrFin r
    inferInstanceAs (Fintype ((Address l ⊕ Inp Node l) ⊕ (Address r ⊕ Inp Node r)))

def assign : ∀ s, (Address s → Ans) ≃ Orc Node Ans s
  | tip _ => (show (Empty → Ans) ≃ Unit from Equiv.ofUnique _ _)
  | join _ _ l r =>
    (Equiv.sumArrowEquivProdArrow _ _ Ans).trans (Equiv.prodCongr
      ((Equiv.sumArrowEquivProdArrow _ _ Ans).trans (Equiv.prodCongr (assign l) (Equiv.refl _)))
      ((Equiv.sumArrowEquivProdArrow _ _ Ans).trans (Equiv.prodCongr (assign r) (Equiv.refl _))))

theorem uniformProject {D J A : Type} [Fintype D] [Fintype J] [Fintype A] [DecidableEq D]
    (p : Placement D J) (e : (J → Ans) ≃ A) (score : A → ℚ) :
    umean (D → Ans) (fun t => score (e (fun j => t (p.pick t j)))) = umean A score := by
  rw [p.refresh]
  refine Eq.trans ?_ (umean_const (D → Ans) (umean A score))
  apply umean_congr
  intro t
  simp only [p.same,p.fresh]
  exact umean_equiv e score

theorem bridgePr {A : Type} [Fintype A] (P : A → Prop) :
    (umean A (fun t => if P t then (1:ℚ) else 0):ℝ) = pr P := by
  rw [pr_card,umean,Rat.cast_div,Rat.cast_natCast,←sum_filter]
  simp

variable {D : Type} [Fintype D] [DecidableEq D]
abbrev TopSites := Address (tr 3)
def project (p : Placement D TopSites) (t : D → Ans) : Tape :=
  assign (tr 3) (fun j => t (p.pick t j))
def price (p : Placement D TopSites) (t : D → Ans) : ℚ :=
  if emptyTop (project p t) then 1 else 0

theorem transfer (p : Placement D TopSites) :
    umean (D → Ans) (price p) ≤ (1:ℚ)/2^132 := by
  apply (Rat.cast_le (K:=ℝ)).mp
  have m := uniformProject p (assign (tr 3)) (fun t => if emptyTop t then (1:ℚ) else 0)
  unfold price project
  rw [m,bridgePr]
  rw [Rat.cast_div,Rat.cast_one,Rat.cast_pow,Rat.cast_ofNat]
  exact topFailure
#print axioms transfer
end
end Alias29.Shortage
