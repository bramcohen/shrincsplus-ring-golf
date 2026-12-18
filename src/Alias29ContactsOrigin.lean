import Alias29ContactsTransfer
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Contacts Finset
set_option maxHeartbeats 950000
set_option maxRecDepth 8000

variable {X : Type} (p : X → Path) {w : Path} {S T : Finset X} {M : ℚ}
  {u : ℕ} (key : X → Fin u)

theorem firstTransfer {b : Fin 11} {r : Run} (hu : Width u) (hw : (w.site 0).val < u)
    (old : Sparse p key S 0 M) (sub : T ⊆ S)
    (start : ∀ x ∈ S, (p x).site 0 ≠ w.site 0 ∧ ((p x).site 0).val = (key x).val)
    (ne : T.Nonempty) (h : r.toll=1) (models : ∀ x ∈ T, Models (p x) w (4*b.val) r) :
    r ∈ activeRuns (starts u b.val) (decide (2 ≤ r.first)) ∧
    Sparse p blank T (4*b.val+r.finalBit)
      (M * (startRate u b.val * ((u-1:ℕ):ℚ)) * (r.atom 1).copies/16) := by
  obtain ⟨x,hx⟩ := ne
  have valid := (models x hx).1
  have d : r ≠ .dark := by rintro rfl;contradiction
  have q := Run.span valid d
  let z := (destination w (4*b.val) r).1
  let n := 4*b.val+r.first
  let F := firstFiber u n (w.site 0).val z.val
  have hp : ((unitTape (p x)).pos () 0).val < u := by
    change ((p x).site 0).val < u
    rw [(start x (sub hx)).2];exact (key x).isLt
  have c := priceOrigin (unitTape (p x)) w (b:=b) (j:=⟨r.first,by omega⟩) hu hp hw
    (contact (models x hx) h).1 z
  refine ⟨Run.active valid h _ c.1,?_⟩
  have m := sparseStep p (fun y => (key y,read (p y) 0 n)) F old sub models
    (by omega) (by unfold n;omega) (by omega) (by
      intro y hy
      obtain ⟨e,g⟩ := start y (sub hy)
      refine mem_filter.mpr ⟨mem_univ _,fun eq => e (Fin.ext (g.trans eq)),?_⟩
      have v := position (p y) 0 n
      rw [zero_add,g] at v
      exact v.symm.trans (congrArg Fin.val (contact (models y hy) h).2))
    (fun _ _ _ _ e => Prod.mk.inj e)
  apply sparseMono p m (Finset.Subset.refl _)
  refine scale (n:=n) (d:=0) valid d (Nat.zero_add _) (sparseNonneg p old) ?_ rfl
  rw [h,pow_succ]
  refine c.2.trans (le_of_eq ?_)
  push_cast
  dsimp only [n]
  ring

#print axioms firstTransfer
end Short2755.Primary.RootGame.Alias29.Reentry
