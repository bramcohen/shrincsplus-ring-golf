import Uniform2754ChainRepairGapSpan
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

variable {X : Type} {u b : ℕ} {p : X → Path} {key : X → Fin u}
    {w : Path} {S A T : Finset X} {M : ℚ} {g : Status} {r : Choice}

structure Package (p : X → Path) (key : X → Fin u) (w : Path) (S A : Finset X)
    (b : ℕ) (M : ℚ) (g : Status) : Prop where
  carry : shelf p key w S A b M g
  stable : Closed p A (stop b g)
  untouched : g=.pending → ∀ x, (p x).site 0 ≠ w.site 0 → x∈A
  width : ∀ x∈A,((p x).site 0).val < u

theorem Package.progress (e : Package p key w S A b M g)
    (hu : Width u) (hw : (w.site 0).val < u)
    (hb : b<11) (sub : T⊆S) (ne : T.Nonempty)
    (fit : ∀ x∈T,Choice.Matches (p x) w (4*b) r)
    (mark : Bool) (ok : Available r.radius (r.shape.finalBit-1) mark) :
    Package p key w T (extend p w A b r) (b+1)
      (M*cost g u b mark r) (g.after b r mark) := by
  refine ⟨e.carry.advance hu hw e.width hb sub ne fit mark ok,
    e.carry.span e.stable sub ne fit mark,?_,?_⟩
  · rw [Status.after,extend]
    split
    · exact e.untouched
    split <;> intro h <;> contradiction
  intro x h
  apply e.width
  unfold extend at h
  split at h
  · exact h
  exact (mem_filter.mp h).1

variable {H : Type} [Fintype H] [DecidableEq H] {k : Fin 3}
theorem root (z : Core k) (K : Finset H) (j : H) :
    Package (routeOf k) Prod.fst (routeOf k z)
      (rootSet (routeOf k) (routeOf k z) K j) (rootSet (routeOf k) (routeOf k z) K j)
      0 (rootMass (Event.width k) K j) (rootGroup K j) := by
  have h := rootHistory _ _ (routeOf k z) (widthOK k) (canonical k) K j
  refine ⟨⟨Subset.refl _,h.1,0,le_rfl,fun _ => rfl,h⟩,?_,?_,?_⟩
  · intro x m y p
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [←p.1 0 (Nat.zero_le _)]
    exact (mem_filter.mp m).2
  · intro e x g
    have hn : j∉K := by intro q;simp [rootGroup,q] at e
    simp [rootSet,g,hn]
  intro x _
  rw [(canonical k).1]
  exact x.1.isLt
#print axioms root
#print axioms Package.progress
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
