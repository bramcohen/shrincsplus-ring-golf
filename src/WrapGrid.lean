import GridOrder
namespace Short2755.Primary.Trio.Track.Both
open Windows ShrincsGolfCandidate.CodeW Credit Coverage Finset
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank TrioCross
open _root_.Short2755.Primary.Trio.Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
variable (i : Fin 31) (x : Phys) (v : Helpers i) (R : Matrix (load i))
def cap (s : Index) := umean Word (fun a => if early i x v R s a then (1:ℚ) else 0)
theorem capOne (s : Index) : cap i x v R s ≤ 1 := umean_le_one_of_ind _
theorem below (hi : layer i = 0) (B : Helpers i) (h : inside x v B) (s : Index) :
    cuts i B R x s ≤ cap i x v R s := by
  apply umean_mono
  intro a
  split
  next k =>
    have f : forced i B R x s a := fun r hr c d hd _ => k r hr c d hd
    rw [if_pos (restrict i x v R hi B h s a f)]
  next => split <;> norm_num

def good := ∀ s, 1/255 ≤ cap i x v R s
def upper (h : good i x v R) (s : Index) := bracket (h s) (capOne i x v R s)
def gridCost (n : ℕ) :=
  if h : good i x v R then
    grid (Cert.exactMean n) (Trio.base i * FullGuard.second n) (slots.map (upper i x v R h)) 0
  else 0
theorem scaleNN (n : ℕ) : 0 ≤ Trio.base i * FullGuard.second n :=
  mul_nonneg (div_nonneg (ActiveCert.positive i) (by norm_num)) (umean_nonneg fun _ => sq_nonneg _)
theorem gridNN (n : ℕ) : 0 ≤ gridCost i x v R n := by
  unfold gridCost
  split
  · exact (gridOrder (meanNN n) (scaleNN i n) _).1 _
  · exact le_rfl
theorem gridCover (hi : layer i = 0) (B : Helpers i) (h : inside x v B) :
    FullGuard.payment i B R x ≤ gridCost i x v R (occupancy i B (dest i x)) := by
  unfold FullGuard.payment
  split
  next a =>
    have u : good i x v R := fun s => (rankSmall i B R x s (a s)).trans (below i x v R hi B h s)
    rw [gridCost,dif_pos u,number,stable]
    unfold stages
    apply gridMap (meanNN _) (scaleNN i _)
    intro s
    rw [upper,bracketVal,bracketVal]
    exact below i x v R hi B h s
  next => exact gridNN i x v R _
#print axioms gridCover
end
end Short2755.Primary.Trio.Track.Both
