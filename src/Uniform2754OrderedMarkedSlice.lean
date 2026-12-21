import Uniform2754OrderedPendingHistory
import Uniform2754ChainOrderedProofNative
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Ordered
open Contacts Paired Paired.Forest Finset
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000

variable {k : Fin 3} {A T : Finset (Core k)} {d i j lag m : ℕ} {w : Path} {M : ℚ}

open _root_.Short2755.Primary.RootGame.Alias29.Geometry

def sliceFee (t lag m : ℕ) : Status → ℚ
  | .centered => 0
  | .pending => 1/2048
  | .released a l rad paid => fee lag (t+lag) m (4*a+l+1) rad / prepaid rad paid

theorem markedSlice {s : Status} {x : ℤ}
    (hw : (w.site 0).val < Event.width k)
    (e : Slice k A w i M s) (sub : T ⊆ A)
    (date : 27 ≤ i+1) (last : i+1+j ≤ 44)
    (small : j+2 ≤ m) (short : m ≤ 10) (hl : lag ≤ 3)
    (marks : ∀ v ∈ T, markAt (routeOf k v) w i j x) :
    Sparse (routeOf k) blank T (i+1+j) (M * sliceFee (i+1) lag m s) := by
  have nn : 0 ≤ M := (Nat.cast_nonneg _).trans e.mass
  cases s with
  | centered =>
    have empty : T = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro v hv
      have hit := (returnCenter (marks v hv) (by omega) (h:=0) (by omega)
        (e.live rfl v (sub hv))).1
      omega
    intro V v _
    rw [empty] at v
    rw [Subset.antisymm v (empty_subset _),card_empty,Nat.cast_zero,zero_mul,sliceFee,mul_zero]
  | pending =>
    have hits : ∀ v ∈ T, (routeOf k v).site (i+1+j) = target (frame w i) j x :=
      fun v hv => locate (marks v hv).2.2
    apply sparseMono _ (initialPin hw (pendingHistory hw e) sub (show True by trivial) last hits)
      (Subset.refl _)
    exact mul_le_mul_of_nonneg_left (pending (widthOK k) (by omega) last) nn
  | released a b rad paid =>
    obtain ⟨_,time,av,rel,same⟩ := e.freed a b rad paid rfl
    have pos := prepaidPos av
    have src : Sparse (routeOf k) blank A (4*a+b+1) (M/prepaid rad paid) :=
      sparseMono _ (closedSparse (d:=4*a+b+1) (by omega) e.closed) (Subset.refl _)
        ((le_div_iff₀ pos).mpr e.size)
    have rr : rad ≤ 4 := by have := av.1;omega
    rcases T.eq_empty_or_nonempty with emp|⟨v,hv⟩
    · subst T
      intro V vv _
      rw [Subset.antisymm vv (empty_subset _),card_empty,Nat.cast_zero,zero_mul,sliceFee]
      exact mul_nonneg nn (div_nonneg (fee_nn ..) pos.le)
    rw [sliceFee,←mul_div_assoc,mul_div_right_comm]
    exact charge_pin small short (by omega) rr rfl hl last src sub
      (fun u hu => same u (sub hu) v (sub hv)) (fun u hu => rel u (sub hu)) marks
#print axioms markedSlice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Ordered
