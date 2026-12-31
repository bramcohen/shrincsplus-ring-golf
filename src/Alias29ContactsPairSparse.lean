import Alias29ContactsPairSegment
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Finset
set_option maxHeartbeats 1000000
set_option maxRecDepth 7600
variable {X K : Type} (p : X → Path)
theorem sparseStep {key : X → K} {S T : Finset X} {d n s : ℕ} {M : ℚ}
    {r : Choice} {w : Path} {B : Type} [DecidableEq B] (f : X → B) (F : Finset B)
    (old : Sparse p key S d M) (sub : T ⊆ S)
    (models : ∀ x ∈ T, Choice.Matches (p x) w s r)
    (span : r.shape.first ≤ r.shape.finalBit) (time : d+n=s+r.shape.first) (last : s+r.shape.finalBit ≤ 44)
    (h : ∀ x ∈ T, f x ∈ F)
    (agreement : ∀ x ∈ T, ∀ y ∈ T, f x=f y →
      key x=key y ∧ read (p x) d n = read (p y) d n) :
    Sparse p blank T (s+r.shape.finalBit) (F.card*M/2^(s+r.shape.finalBit-d)) := by
  intro U u e
  rw [le_div_iff₀ (by positivity),mul_assoc,← pow_add,
    show 44-(s+r.shape.finalBit)+(s+r.shape.finalBit-d)=44-d by omega]
  refine groupCount f U F (fun x hx => h x (u hx)) M _ ?_
  intro V v same
  apply old V (v.trans (u.trans sub))
  intro x hx y hy
  have hx' := u (v hx)
  have hy' := u (v hy)
  have a := agreement x hx' y hy' (same x hx y hy)
  refine ⟨a.1,?_⟩
  intro i lo hi
  by_cases pre : i < d+n
  · have q := congrFun a.2 (⟨i-d,by omega⟩ : Fin n)
    simp only [read,show d+(i-d)=i by omega] at q
    exact q
  by_cases tail : s+r.shape.finalBit ≤ i
  · exact (e x (v hx) y (v hy)).2 i tail hi
  have q := Choice.fixed (models x hx') (models y hy') (i:=i-s) (by omega) (by omega)
  rw [show s+(i-s)=i by omega] at q
  exact q

theorem priceOrigin {a w : Path} {b : Fin 11} {j : Fin 4}
    {u : ℕ} (hu : Width u) (ha : (a.site 0).val < u) (hw : (w.site 0).val < u)
    (m : Demand a w (4*b.val+j.val)) (r : Site) :
    starts u b.val ≤ j.val ∧
    ((firstFiber u (4*b.val+j.val) (w.site 0).val r.val).card : ℚ) ≤
      startRate u b.val * (2*(u-1)*2^(4*b.val+j.val) : ℕ) := by
  have d := of_decide_eq_true (startCertified hu b)
  obtain ⟨i,jj⟩ := d.2.2 j (demandReachable ha hw m)
  refine ⟨i,?_⟩
  have c := (Nat.mul_le_mul_right _ (firstCap hw r.isLt)).trans jj
  unfold startRate
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (Nat.cast_pos.mpr d.1)).mpr
  exact_mod_cast c

#print axioms sparseStep
#print axioms priceOrigin
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
-- probe orig032 1231
