import Uniform2754ChainHistoryTight
import Uniform2754ChainBinsSweep
import Alias29ContactsPairOwner
import Alias29ContactsNormalized
namespace Short2755.Primary.RootGame.Alias29.Reentry.ChainBins
open Finset Contacts Paths Paired.ChainHistory PhysicalRanks
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000

variable {H X : Type} [Fintype H] [DecidableEq H] [Fintype X] [DecidableEq X]
  {u : ℕ} (p : X → Path) (key : X → Fin u) (v : Word44)

def numerator (u : ℕ) (F : Table H) (i : ℕ) :=
  ∑ K : Finset H, (((u-1:ℕ):ℚ)^(Fintype.card H-K.card)) *
    F (fun j => kind 0 (Paired.rootGroup K j)) i

theorem root (hu : Width u) (auth : Authentic p key)
    {U : (H → X) → Terms} {F : Table H} (q : Good p key v U 0 F) (i : ℕ) (hi : i ≤ 65) :
    (∑ a, value p v U a 0 i) ≤ (2:ℚ)^(44*Fintype.card H) * numerator u F i := by
  let A := fun K : Finset H => Fintype.piFinset (rootSet p (fromRoute v) K)
  have cover : ∀ a ∈ univ, ∃ K, a ∈ A K := by
    intro a _
    refine ⟨univ.filter (fun j => (p (a j)).site 0=(fromRoute v).site 0),?_⟩
    simp [A,rootSet,Fintype.mem_piFinset]
  refine (splitSum _ _ cover (fun a => value p v U a 0 i)
    (fun a => balancePos _ _ (U a).hm (U a).hd (U a).hx _ _)).trans ?_
  rw [numerator,mul_sum]
  apply sum_le_sum
  intro K _
  have e := q _ _ (Paired.rootHistory p key _ hu auth K)
    (fun j => by unfold Paired.rootGroup; split <;> trivial) i hi
  rw [exactRoot,mul_assoc] at e
  exact e

def Final (p : X → Path) (key : X → Fin u) (v : Word44) (c : ℚ) (F : Table H) :=
  ∀ {g : H → Paired.Status} (S : H → Finset X) (M : H → ℚ),
    (∀ j, Paired.History p key (fromRoute v) (S j) 11 (M j) (g j)) →
    (∀ j, Paired.ChainHistory.ordinary (g j)) →
    ∃ a : Bool → ℚ, (∀ sq, 0 ≤ a sq) ∧
      (∀ sq : Bool, (∑ h ∈ Fintype.piFinset S,
        momentAt ((fromRoute v).site 44) (sitesOf p h) (if sq then 2 else 1)) ≤
        (∏ j, M j)*a sq) ∧
      ∀ i, i ≤ 65 → endCost a (Fintype.card H) (count g) c i / c ≤ F (fun j => kind 11 (g j)) i

omit [Fintype X] in
theorem standard (hu : Width u) (hw : ((fromRoute v).site 0).val < u)
    {c : ℚ} {F : Table H}
    (last : ∀ g i, i ≤ 65 → endCost (finalFee g) (Fintype.card H) (count g) c i / c ≤
       F (fun j => kind 11 (g j)) i) : Final p key v c F := by
  intro g S M old og
  exact ⟨finalFee g,fun _ => by unfold finalFee;dsimp only;positivity,
    Paired.ChainHistory.terminal hu hw old og,last g⟩

omit [Fintype X] in
theorem lastGood (hu : Width u) (hw : ((fromRoute v).site 0).val < u)
    {c : ℚ} (hc : 0 < c) {F : Table H} (last : Final p key v c F) :
    Good p key v (unitTerms p v c hc.le) 11 F := by
  intro g S M old og i hi
  obtain ⟨a,pos,cap,bound⟩ := last S M old og
  have e := endBound old a pos cap c hc.le i
  simp_rw [valueScale] at e
  rw [←mul_sum] at e
  apply le_of_mul_le_mul_left _ hc
  rw [mul_left_comm]
  refine e.trans (mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun j _ =>
    (Nat.cast_nonneg _).trans (Paired.totalHistory hu hw (old j))))
  exact ((div_le_iff₀ hc).mp (bound i hi)).trans_eq (mul_comm _ _)

theorem normalized (hu : Width u) (hw : ((fromRoute v).site 0).val < u)
    (auth : Authentic p key) (card : Fintype.card X = u*2^44)
    (x : Word44 → ℚ) (hx : ∀ w, 0 ≤ x w)
    {c : ℚ} (hc : 0 < c) (small : x v ≤ c)
    {F : ℕ → Table H} (nz : ∀ b ≤ 11, ∀ s j, 0 ≤ F b s j)
    (ok : ∀ b < 11, Step p key v b (F b) (F (b+1)))
    (last : Final p key v c (F 11)) :
    avg (fun a : H → X => avg (fun y : Strip H =>
      (localPrefix (paths (p ∘ a)) (stripDigits y) (fun _ _ => false)
        (guardData (p ∘ a)) x hx).bound v)) ≤
    x v * (numerator u (F 0) 16 / (u:ℚ)^Fintype.card H) := by
  have q : Good (H:=H) p key v (unitTerms p v c hc.le) 0 (F 0) :=
    allBlocks hu hw (fun a => by rw [auth.1];exact (key a).isLt) nz ok
      (lastGood p key v hu hw hc last) 0 (by decide)
  have z := root p key v hu auth q 16 (by decide)
  simp_rw [←tie p v _ x hx]
  simp_rw [valueScale]
  rw [avgTimes]
  refine mul_le_mul_of_nonneg_left (le_trans (avgMono (fun a => valueUp p v (hx v) hc.le small a 0 16)) ?_) (hx v)
  rw [avg,Fintype.card_fun,card,Nat.cast_pow,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
    mul_pow,←pow_mul]
  refine (div_le_div_of_nonneg_right z (by positivity)).trans_eq ?_
  rw [mul_comm ((2:ℚ)^_),mul_div_mul_right _ _ (by positivity)]

omit [DecidableEq H] in
theorem ticketPositive (g : H → Paired.Status) (sq : Bool) : 0 ≤ tightPrice g sq := by
  unfold tightPrice
  suffices h : ∀ (l : List H) (n : ℕ), 0 ≤ Saturate.run
      (fun i => Saturate.cell (count g) i sq) (l.map (Paired.ChainHistory.ticket g)) n by exact h _ _
  intro l
  induction l with
  | nil =>
    intro n
    rw [List.map_nil,Saturate.run,Saturate.simpleEq,Saturate.reduced _ _ _ (min_le_left _ _)]
    positivity
  | cons j l ih =>
    intro n
    rw [List.map_cons,Saturate.run]
    have a := ticketOK g j
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr a.2) (ih _)) (mul_nonneg a.1 (ih _))

omit [Fintype X] in
theorem tight (hu : Width u) (hw : ((fromRoute v).site 0).val < u)
    {c : ℚ} {F : Table H}
    (last : ∀ g i, i ≤ 65 → endCost (tightPrice g) (Fintype.card H) (count g) c i / c ≤
       F (fun j => kind 11 (g j)) i) : Final p key v c F := by
  intro g S M old og
  exact ⟨tightPrice g,ticketPositive g,tightTerminal hu hw old og,last g⟩

theorem binomial (u : ℕ) (F : Table H) (i : ℕ) (f : ℕ → ℚ)
    (e : ∀ K : Finset H, F (fun j => kind 0 (Paired.rootGroup K j)) i = f K.card) :
    numerator u F i = ∑ k ∈ range (Fintype.card H+1), ((Fintype.card H).choose k : ℚ) *
      (((u-1:ℕ):ℚ)^(Fintype.card H-k)*f k) := by
  let h (k : ℕ) := ((u-1:ℕ):ℚ)^(Fintype.card H-k)*f k
  have t : numerator u F i = ∑ K : Finset H, h K.card := by simp_rw [numerator,e];rfl
  rw [t,← powerset_univ,sum_powerset_apply_card]
  simp [h,nsmul_eq_mul]

theorem quoteClosed {m d c : ℚ} (hm : 0 ≤ m) (hc : 0 < c) :
    quote m d c / c = if 2*(d*c) ≤ m then d*c else m-m*m/(4*(d*c)) := by
  unfold quote Alias29.keep
  rw [mul_assoc]
  split
  · field_simp
    <;> ring
  rename_i e
  have hd : d ≠ 0 := by intro h;subst d;apply e;simpa
  field_simp
  <;> ring

#print axioms normalized
#print axioms tight
#print axioms binomial
#print axioms quoteClosed
end
end Short2755.Primary.RootGame.Alias29.Reentry.ChainBins
