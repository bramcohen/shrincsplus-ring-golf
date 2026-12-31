import Alias29ContactsPairSparse
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Finset
set_option maxHeartbeats 950000
set_option maxRecDepth 8000

variable {X : Type} (p : X → Path) {w : Path} {S T : Finset X} {M : ℚ}
  {u : ℕ} (key : X → Fin u)

theorem firstTransfer {b : Fin 11} {r : Choice} (hu : Width u) (hw : (w.site 0).val < u)
    (old : Sparse p key S 0 M) (sub : T ⊆ S)
    (start : ∀ x ∈ S, (p x).site 0 ≠ w.site 0 ∧ ((p x).site 0).val = (key x).val)
    (ne : T.Nonempty) (h : r.shape.toll=1) (models : ∀ x ∈ T, Choice.Matches (p x) w (4*b.val) r) :
    r.shape ∈ activeRuns (starts u b.val) (decide (2 ≤ r.shape.first)) ∧
    Sparse p blank T (4*b.val+r.shape.finalBit)
      (M * (startRate u b.val * ((u-1:ℕ):ℚ)) * (r.shape.atom 1).copies/16) := by
  obtain ⟨x,hx⟩ := ne
  have valid := Choice.valid (models x hx)
  have d : r.shape ≠ .dark := by intro eq;rw [eq] at h;contradiction
  have q := Run.span valid d
  let z := r.site w (4*b.val)
  let n := 4*b.val+r.shape.first
  let F := firstFiber u n (w.site 0).val z.val
  have hp : ((p x).site 0).val < u := by
    change ((p x).site 0).val < u
    rw [(start x (sub hx)).2];exact (key x).isLt
  have c := priceOrigin (b:=b) (j:=⟨r.shape.first,by omega⟩) hu hp hw
    (Choice.need (models x hx) h).1 z
  refine ⟨Run.active valid h _ c.1,?_⟩
  have m := sparseStep p (fun y => (key y,read (p y) 0 n)) F old sub models
    (by omega) (by unfold n;omega) (by omega) (by
      intro y hy
      obtain ⟨e,g⟩ := start y (sub hy)
      refine mem_filter.mpr ⟨mem_univ _,fun eq => e (Fin.ext (g.trans eq)),?_⟩
      have v := position (p y) 0 n
      rw [zero_add,g] at v
      exact v.symm.trans (congrArg Fin.val (Choice.need (models y hy) h).2))
    (fun _ _ _ _ e => Prod.mk.inj e)
  apply sparseMono p m (Finset.Subset.refl _)
  refine scale (n:=n) (d:=0) valid d (Nat.zero_add _) (sparseNonneg p old) ?_ rfl
  rw [h,pow_succ]
  refine c.2.trans (le_of_eq ?_)
  push_cast
  dsimp only [n]
  ring

theorem backTransfer {b a i : ℕ} {rad : ℕ} {mark : Bool} (ok : Available rad i mark)
    (old : Sparse p blank S (4*a+i+1) M) (sub : T ⊆ S) (hi : i < 4)
    (hb : b < 11) (past : a < b)
    (release : ∀ x ∈ S, Released (p x) w (4*a+i+1) rad)
    (same : ∀ x ∈ S, ∀ y ∈ S, (p x).site (4*a+i+1)=(p y).site (4*a+i+1))
    (ne : T.Nonempty) (h : r.shape.toll=1) (models : ∀ x ∈ T, Choice.Matches (p x) w (4*b) r) :
    Sparse p blank T (4*b+r.shape.finalBit)
      (M * (prepaid rad mark * enter (b-a) r.shape.first (premium rad mark) / 4096 : ℚ) *
        (r.shape.atom 1).copies/16) := by
  obtain ⟨x,hx⟩ := ne
  have valid := Choice.valid (models x hx)
  have d : r.shape ≠ .dark := by intro eq;rw [eq] at h;contradiction
  have q := Run.span valid d
  let n := 4*b+r.shape.first-(4*a+i+1)
  have time : 4*a+i+1+n=4*b+r.shape.first := by unfold n;omega
  let z := r.site w (4*b)
  let F := fiber ((p x).site (4*a+i+1)).val n z.val
  have m := sparseStep p (fun y => read (p y) (4*a+i+1) n) F old sub models
    (by omega) time (by omega) (by
      intro y hy
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      have v := position (p y) (4*a+i+1) n
      rw [time,same y (sub hy) x (sub hx),(Choice.need (models y hy) h).2] at v
      exact v.symm) (fun _ _ _ _ e => ⟨rfl,e⟩)
  apply sparseMono p m (Finset.Subset.refl _)
  refine scale valid d time (sparseNonneg p old) ?_ rfl
  have u := (Choice.need (models x hx) h).1
  rw [← time] at u
  have c := demandPrice (release x (sub hx)) u ok hi
    (show r.shape.first < 4 by omega) (age:=b-a) (by omega)
  have k := (Nat.mul_le_mul_right 4096 (show F.card ≤ ceiling (2^n) from fiberCap ..)).trans c
  rw [h,pow_succ,div_mul_eq_mul_div,le_div_iff₀ (by norm_num),mul_comm _ (2:ℚ)]
  exact_mod_cast k

#print axioms firstTransfer
#print axioms backTransfer
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
-- probe orig032 1231
