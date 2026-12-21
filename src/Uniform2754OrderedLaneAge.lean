import Uniform2754OrderedReuse
import Uniform2754OrderedPositions
import Uniform2754OrderedLaneJoin
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Ordered
open Contacts Paired Finset _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Uniform2754.OrderedAssign.Placement
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 17000

variable {a w : Path} {i t h cap n : ℕ} {l r : ℤ} {g : List Cover.Tile}

def appointment (g : List Cover.Tile) (b : Fin g.length) :=
  (g.get b).1 + if b.val+1=g.length then 1 else 0

def independentVisit (a w : Path) (t : ℕ) (x : ℤ) (j : ℕ) :=
  t = 44 ∨ AliasSite (a.site t) (w.site t) ∨ (a.site t=w.site t ∧ x < size j)

theorem waitFor (lim : cap ≤ h) (hg : g ∈ Cover.routes h cap n l r)
    (b : Fin g.length) (small : (g.get b).1 ≤ 8)
    (date : i+1 ≤ 32) (later : i+1 ≤ t) (other : b.val+1=g.length → t ≠ i+1+(g.get b).1)
    (m : markAt a w i (g.get b).1 (g.get b).2)
    (free : independentVisit a w t (g.get b).2 (g.get b).1) :
    i+1+(if b.val=0 then 9 else 10) ≤ t := by
  obtain ⟨left,right⟩ := Cover.positions lim hg b
  obtain ⟨d,rfl⟩ : ∃ d, t=i+1+d := ⟨t-(i+1),by omega⟩
  rcases free with guard|hitAlias|⟨same,outer⟩
  · split <;> omega
  · rcases returnAlias m small hitAlias with ⟨eq,z⟩|⟨lo,edge⟩
    · by_cases e : b.val+1=g.length
      · have := other e
        omega
      exact False.elim ((right e).ne z)
    split
    · omega
    next ne =>
      have := left (Or.inr ne)
      omega
  have u : 10 ≤ d := by
    by_contra! bad
    exact outer.ne (returnCenter m (by omega) (by omega) same).2
  split <;> omega

theorem laneCharge {X : Type} {p : X → Path} {T : Finset X} {M : ℚ} {z y : Site}
    (lim : cap ≤ h) (hg : g ∈ Cover.routes h cap n l r) (b : Fin g.length)
    (small : (g.get b).1 ≤ 8) (date : i+1 ≤ 32)
    (lag : ℕ) (slot : Fin 4) (used : slot ≠ 0)
    (other : b.val+1=g.length → t ≠ i+1+(g.get b).1) (lane : i+1+lag+4*slot.val ≤ t) (last : t ≤ 44)
    (old : Sparse p blank T (i+1+(g.get b).1) M)
    (same : ∀ v ∈ T, (p v).site (i+1+(g.get b).1) = z)
    (marks : ∀ v ∈ T, markAt (p v) w i (g.get b).1 (g.get b).2)
    (free : ∀ v ∈ T, independentVisit (p v) w t (g.get b).2 (g.get b).1)
    (hits : ∀ v ∈ T, (p v).site t = y) :
    Sparse p blank T t (M * laneWeights lag g.length b.val (g.get b).1 slot) := by
  rw [laneWeights,if_neg used]
  rcases T.eq_empty_or_nonempty with e | ⟨v,hv⟩
  · intro V sub _
    subst T
    have empty := Subset.antisymm sub (empty_subset _)
    rw [empty,card_empty,Nat.cast_zero,zero_mul]
    exact mul_nonneg (sparseNonneg p old) (_root_.Uniform2754.OrderedAssign.laneFee_pos ..).le
  have wtime := waitFor lim hg b small date (by omega) other (marks v hv) (free v hv)
  have gap : appointment g b ≤ (if b.val=0 then 9 else 10) := by
    unfold appointment
    split_ifs <;> omega
  have ge : (g.get b).1 ≤ appointment g b := Nat.le_add_right _ _
  exact laterSite old same (k:=max (if b.val=0 then 9 else 10) (lag+4*slot.val) -
    appointment g b) (by omega) last hits
#print axioms laneCharge
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Ordered
