import FinePrefix
namespace Short2755.Primary.Trio.Track.Price
open Windows ShrincsGolfCandidate.CodeW Credit Coverage Finset
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank TrioCross
open _root_.Short2755.Primary.Trio.Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000

def tagOf (k : ℕ × Fin 2 × Fin 2) : Fin 3 :=
  if k.1=1024 then 1 else if hot k.1 k.2.1 k.2.2 then 0 else 2

theorem tagged (g : Fin 3 → ℚ) (k : ℕ × Fin 2 × Fin 2) :
    g (tagOf k)=classPrice (g 0) (g 1) (g 2) k := by
  unfold tagOf classPrice
  split_ifs <;> rfl

variable (i : Fin 31)
def taggedCost (t : Fin 3) (p : Phys) :=
  if h : Trio.exceptional p then
    if tagOf (classKey p)=t then direct i p h else 0
  else 0
def top (t : Fin 3) := Block.roof (taggedCost i t)
theorem topLE (t : Fin 3) (u : ℚ) (h : 0 ≤ u)
    (bound : ∀ p (e : Trio.exceptional p), tagOf (classKey p)=t → direct i p e ≤ u) :
    top i t ≤ u := by
  apply Block.roofBound _ _ h
  intro p
  rw [taggedCost]
  split
  · split
    · apply bound;assumption
    · exact h
  · exact h

theorem topAt (p : Phys) (h : Trio.exceptional p) :
    direct i p h ≤ classPrice (top i 0) (top i 1) (top i 2) (classKey p) := by
  rw [←tagged]
  have v := Block.roofAt (taggedCost i (tagOf (classKey p))) p
  rwa [taggedCost,dif_pos h,if_pos rfl] at v

def combine (a c Q H A : ℚ) :=
  (2034/2048)*a + (14/2048)*c + (2*Q + 4*H + 6*A)/8192

theorem mean (a c Q H A : ℚ) (ha : 0 ≤ a) (hac : a ≤ c)
    (q : 0 ≤ Q) (h : 0 ≤ H) (z : 0 ≤ A) (f : Phys → ℚ)
    (wrap : ∀ p, Trio.exceptional p → f p ≤ classPrice Q H A (classKey p))
    (eight : ∀ p, ¬Trio.exceptional p → internal p → f p ≤ c)
    (seven : ∀ p, ¬Trio.exceptional p → ¬internal p → f p ≤ a) :
    umean Phys f ≤ combine a c Q H A := by
  let g (p : Phys) := if Trio.exceptional p then 0 else f p
  have r := mixedMean ha hac (le_refl 0) g (fun p hp => by simp [g,hp])
    (fun p hp k => by simpa [g,hp] using eight p hp k)
    (fun p hp k => by simpa [g,hp] using seven p hp k)
  have b := mix Q H A q h z f wrap
  have d := add_le_add r b
  rw [←umean_add] at d
  have e (p : Phys) : g p + (if Trio.exceptional p then f p else 0) = f p := by
    unfold g;split <;> simp
  simpa only [e,mul_zero,add_zero,combine] using d

def refined (r : Both.ModelRow i) :=
  Cells.weight Windows.G i * ActiveCert.size i *
    combine r.seven r.eight (top i 0) (top i 1) (top i 2)

theorem bound (hi : layer i=0) (r : Both.ModelRow i) :
    TrioCross.amount i (FullGuard.diagCost i) ≤ refined i r := by
  change FullGuard.averageCost i ≤ _
  apply (FullGuard.targetFirst i).trans
  rw [show FullGuard.target i = FullGuard.row i by funext v; exact FullGuard.exactDP i v]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Cells.nonneg _ _) (ActiveCert.positive i))
  apply mean _ _ _ _ _ r.nn r.order (Block.roofZero _) (Block.roofZero _) (Block.roofZero _)
  · exact fun p hp => (FullGuard.traceCover i hi p).trans ((prefixBound i p hi hp).trans (topAt i p hp))
  · exact fun p hp k => (FullGuard.traceCover i hi p).trans ((Both.fromModel i hi r).inside p hp k)
  · exact fun p hp k => (FullGuard.traceCover i hi p).trans ((Both.fromModel i hi r).outsideSeam p hp k)

def refinedPulse := refined i (Both.pulse i)
theorem pulseBound (hi : layer i=0) :
    TrioCross.amount i (FullGuard.diagCost i) ≤ refinedPulse i := bound i hi (Both.pulse i)

#print axioms pulseBound
#print axioms topLE
end
end Short2755.Primary.Trio.Track.Price
