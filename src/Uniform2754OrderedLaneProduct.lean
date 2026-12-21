import Uniform2754OrderedLaneAge
import Uniform2754OrderedPositions
import Uniform2754OrderedLaneJoin
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Ordered
open Contacts Paired Finset _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Uniform2754.OrderedAssign.Placement
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 17000

variable {a w : Path} {i t h cap n : ℕ} {l r : ℤ} {g : List Cover.Tile}


variable {X : Type} {p : X → Path} {T : Finset X} {M : ℚ}

def firstVisit (a w : Path) (i lag : ℕ) (g : List Cover.Tile) (b : Fin g.length)
    (slot : Fin 4) (pin : Pin) :=
  slot ≠ 0 → (b.val+1=g.length → pin.1 ≠ i+1+(g.get b).1) ∧
    i+1+lag+4*slot.val ≤ pin.1 ∧ pin.1 ≤ 44 ∧
    independentVisit a w pin.1 (g.get b).2 (g.get b).1 ∧ a.site pin.1=pin.2

theorem laneBound (lim : cap ≤ h) (hg : g ∈ Cover.routes h cap n l r) (b : Fin g.length)
    (small : (g.get b).1 ≤ 8) (date : i+1 ≤ 32)
    (lag : ℕ) (slot : Fin 4) (pin : Pin)
    (old : Sparse p blank T (i+1+(g.get b).1) M)
    (marks : ∀ v ∈ T, markAt (p v) w i (g.get b).1 (g.get b).2)
    (hits : ∀ v ∈ T, firstVisit (p v) w i lag g b slot pin) :
    (T.card:ℚ) ≤ M * laneWeights lag g.length b.val (g.get b).1 slot := by
  by_cases u : slot=0
  · rw [laneWeights,if_pos u,mul_one]
    exact sparseCount old
  rcases T.eq_empty_or_nonempty with e | ⟨v,hv⟩
  · rw [e,card_empty,Nat.cast_zero,laneWeights,if_neg u]
    exact mul_nonneg (sparseNonneg p old) (_root_.Uniform2754.OrderedAssign.laneFee_pos ..).le
  have same : ∀ x ∈ T, (p x).site (i+1+(g.get b).1) =
      target (frame w i) (g.get b).1 (g.get b).2 := fun x hx => locate (marks x hx).2.2
  obtain ⟨other,lane,last,_,_⟩ := hits v hv u
  exact sparseCount (laneCharge lim hg b small date lag slot u other lane last old same marks
    (fun x hx => (hits x hx u).2.2.2.1) (y:=pin.2) (fun x hx => (hits x hx u).2.2.2.2))

theorem laneProduct (lim : cap ≤ h) (hg : g ∈ Cover.routes h cap n l r) (short : n ≤ 10)
    (date : i+1 ≤ 32) (lag : ℕ) (plan : _root_.Uniform2754.OrderedAssign.Placement.Plan g.length) (pins : Fin g.length → Pin)
    (U : Fin g.length → Finset X) (c : Fin g.length → ℚ)
    (old : ∀ b, Sparse p blank (U b) (i+1+(g.get b).1) (c b))
    (marks : ∀ b, ∀ v ∈ U b, markAt (p v) w i (g.get b).1 (g.get b).2)
    (hits : ∀ b, ∀ v ∈ U b, firstVisit (p v) w i lag g b (plan b) (pins b))
    (depth : ∀ b, (g.get b).1+2 ≤ n) :
    ((Fintype.piFinset U).card:ℚ) ≤
      (∏ b, c b) * ∏ b : Fin g.length, laneWeights lag g.length b.val (g.get b).1 (plan b) := by
  rw [Fintype.card_piFinset,Nat.cast_prod,←prod_mul_distrib]
  apply prod_le_prod (fun _ _ => Nat.cast_nonneg _)
  intro b _
  exact laneBound lim hg b (by have := depth b;omega) date lag (plan b) (pins b)
    (old b) (marks b) (hits b)
#print axioms laneProduct
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Ordered
