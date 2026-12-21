import Uniform2754OrderedMarkerPoint
import Alias29PinChain
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Ordered
open Contacts _root_.Short2755.Primary.RootGame.Alias29.Geometry
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000

variable {a w : Path} {i j r b : ℕ} {x : ℤ}
open Paired Finset
noncomputable section

def alignedFee (t m : ℕ) : Status → ℚ
  | .centered => 0
  | .pending => 1/2048
  | .released a l rad paid => fee 0 t m (4*a+l+1) rad / prepaid rad paid

theorem pending {u t : ℕ} (hu : Width u) (l : 27 ≤ t) (r : t ≤ 44) :
    startPin u b t .pending ≤ 1/2048 := by
  have k : ∀ d : Fin 18, (ceiling (u*2^(27+d.val))-2^(27+d.val)/2049)*2048 ≤
      2^(27+d.val)*(u-1) := by
    rcases hu with rfl|rfl|rfl <;> decide +kernel
  obtain ⟨d,h⟩ : ∃ d : Fin 18, t=27+d.val := ⟨⟨t-27,by omega⟩,by simp;omega⟩
  subst t
  have v : 0<u-1 := by rcases hu with rfl|rfl|rfl <;> decide
  rw [startPin,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast k d

variable {X : Type} {p : X → Path} {S T : Finset X} {M : ℚ}
  {u : ℕ} {key : X → Fin u} {g : Status}

theorem aligned {m : ℕ} (hu : Width u) (hw : (w.site 0).val < u)
    (old : Paired.History p key w S b M g) (sub : T ⊆ S)
    (date : 4*b = i+1) (late : 27 ≤ i+1) (finish : i+1+j ≤ 44)
    (legal : j+2 ≤ m) (short : m ≤ 10)
    (marks : ∀ v ∈ T, markAt (p v) w i j x) :
    Sparse p blank T (i+1+j) (M * alignedFee (i+1) m g) := by
  have hits : ∀ v ∈ T, (p v).site (i+1+j) = target (frame w i) j x :=
    fun v hv => locate (marks v hv).2.2
  have nn : 0 ≤ M := (Nat.cast_nonneg _).trans (Paired.totalHistory hu hw old)
  rcases T.eq_empty_or_nonempty with h|⟨v,hv⟩
  · subst T
    intro V sub' _
    have e : V = ∅ := Finset.Subset.antisymm sub' (empty_subset _)
    rw [e,card_empty,Nat.cast_zero,zero_mul]
    apply mul_nonneg nn
    cases g <;> rw [alignedFee]
    · norm_num
    exact div_nonneg (fee_nn ..) (Nat.cast_nonneg _)
  cases g with
  | centered =>
    have here := (old.1 v (sub hv)).mpr rfl
    rw [date] at here
    have hit := (returnCenter (marks v hv) (by omega) (h:=0) (by omega) here).1
    omega
  | pending =>
    apply sparseMono p (initialPin hw old sub (show True by trivial) finish hits) (Subset.refl _)
    exact mul_le_mul_of_nonneg_left (pending hu (by omega) finish) nn
  | released a l rad paid =>
    have rel := old.2.2.2.2.2.1 v (sub hv)
    have time : 4*a+l+1 ≤ i+1 := by
      have := old.2.2.1
      have := old.2.2.2.1
      omega
    have radius : rad ≤ 4 := by
      have av := old.2.2.2.2.1.1
      omega
    apply sparseMono p (initialPin hw old sub (show 4*a+l+1 ≤ i+1+j by omega)
      finish hits) (Subset.refl _)
    apply mul_le_mul_of_nonneg_left _ nn
    rw [startPin,alignedFee]
    exact div_le_div_of_nonneg_right
      (rate_le (marks v hv) legal short rel time radius (by simp) (by decide)) (Nat.cast_nonneg _)

theorem aligned_chain {m : ℕ} (hu : Width u) (hw : (w.site 0).val < u)
    (old : Paired.History p key w S b M g) (sub : T ⊆ S)
    (date : 4*b = i+1) (late : 27 ≤ i+1) (finish : i+1+j ≤ 44)
    (legal : j+2 ≤ m) (short : m ≤ 10)
    (marks : ∀ v ∈ T, markAt (p v) w i j x)
    (l : List Pin) (ok : valid (i+1+j) l) (later : ∀ v ∈ T, visits (p v) l) :
    (T.card:ℚ) ≤ (M * alignedFee (i+1) m g) * factor (i+1+j) l :=
  chain (aligned hu hw old sub date late finish legal short marks)
    (y:=target (frame w i) j x) (fun v hv => locate (marks v hv).2.2) l ok later

#print axioms aligned_chain
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Ordered
