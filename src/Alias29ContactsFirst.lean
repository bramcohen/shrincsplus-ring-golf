import Alias29ContactsBill
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

variable {H X : Type} [Fintype H] [DecidableEq H] [Fintype X] [DecidableEq X]
  {u : ℕ} (p : X → Path) (key : X → Fin u) (w : Path)
  (v : Word44) (U : (H → X) → Terms)
def firstNumerator (u q : ℕ) (F : Next) :=
  ∑ k ∈ range (q+1), (q.choose k:ℚ) * (((u-1:ℕ):ℚ)^(q-k) * F (zeroState k) 0)

theorem firstSum (hu : Width u) (auth : Authentic p key) {F : Next}
    (h : Good p key v U 0 F) :
    (∑ a, value p v U a 0 0) ≤ (2:ℚ)^(44*Fintype.card H) * firstNumerator u (Fintype.card H) F := by
  let A := fun K : Finset H => Fintype.piFinset (rootSet p (fromRoute v) K)
  have cover : ∀ a ∈ univ, ∃ K, a ∈ A K := by
    intro a _
    refine ⟨univ.filter (fun j => (p (a j)).site 0=(fromRoute v).site 0),?_⟩
    simp [A,rootSet,Fintype.mem_piFinset]
  refine (splitSum _ _ cover (fun a => value p v U a 0 0)
    (fun a => balancePos _ _ (U a).hm (U a).hd (U a).hx _ _)).trans ?_
  let f (k : ℕ) := ((u-1:ℕ):ℚ)^(Fintype.card H-k) * F (zeroState k) 0
  have z : firstNumerator u (Fintype.card H) F = ∑ K : Finset H, f K.card := by
    rw [← powerset_univ,sum_powerset_apply_card]
    simp [firstNumerator,f,nsmul_eq_mul]
  rw [z,mul_sum]
  apply sum_le_sum
  intro K _
  have e := h (rootView K) _ _ (rootHistory p key _ hu auth K) 0 (by decide)
  rw [exactRoot,rootCount,mul_assoc] at e
  exact e

theorem firstPrice (hu : Width u) (hw : ((fromRoute v).site 0).val < u)
    (auth : Authentic p key) (card : Fintype.card X = u*2^44) (hq : Fintype.card H ≤ 28)
    {F : ℕ → Next} (nz : ∀ b ≤ 11, ∀ s j, 0 ≤ F b s j)
    (price : ∀ b < 11, Step H u b (F b) (F (b+1)))
    (last : ∀ s i, i ≤ 65 → endPrice (Fintype.card H) unitScale s i / unitScale ≤ F 11 s i) :
    avg (fun a : H → X => value p v (unitTerms p v unitScale scalePos.le) a 0 0) ≤
    firstNumerator u (Fintype.card H) (F 0) / (u:ℚ)^Fintype.card H := by
  have q : Good (H:=H) p key v (unitTerms p v unitScale scalePos.le) 0 (F 0) :=
    allBlocks hu hw (fun a => by rw [auth.1];exact (key a).isLt) hq nz price
      (normalizedLast p key v hu hw scalePos last) 0 (by decide)
  have z := firstSum p key v _ hu auth q
  rw [avg,Fintype.card_fun,card,Nat.cast_pow,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
    mul_pow,←pow_mul]
  refine (div_le_div_of_nonneg_right z (by positivity)).trans_eq ?_
  rw [mul_comm ((2:ℚ)^_),mul_div_mul_right _ _ (by positivity)]

omit [Fintype X] [DecidableEq X] in
theorem linearFactor (a : H → X) (x : Word44 → ℚ) (hx : ∀ w, 0 ≤ x w) :
    let t (y : Strip H) := localPrefix (paths (p ∘ a)) (stripDigits y)
      (fun _ _ => false) (guardData (p ∘ a)) x hx
    avg (fun y => (t y).x v * (t y).m v) =
      x v * value p v (unitTerms p v unitScale scalePos.le) a 0 0 := by
  intro t
  unfold value balance
  rw [←avgTimes]
  apply congrArg avg
  funext y
  simp only [t,localPrefix,score,framesEq,Lanes.pay,ite_self,if_true,one_mul,unitTerms,terms]
  ring
#print axioms firstPrice
#print axioms linearFactor
end
end Short2755.Primary.RootGame.Alias29.Reentry

-- rss41003
