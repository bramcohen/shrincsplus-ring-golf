import Alias29PayPolicy
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Paths _root_.Alias29
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
variable {H : Type} [Fintype H] [DecidableEq H] {g : H → Stage} {b : ℕ} (o : Overlay b g)
  (f : Frame g) (tag : ℕ → ℕ → Bool) (F : Next) (r : ℕ)
def mixCost (b s q r k a c : ℕ) (z : Count) (tag : ℕ → ℕ → Bool) (F : Next) :=
  let t := k+a+c
  let u := hitUnit b q r t z (tag t) F
  Frame.tableCost b s 0 k a c (u 0) +
    (Frame.tableCost b s 2 k a c (u 1) - Frame.tableCost b s 0 k a c (u 1))/2 +
    Frame.markCost b s k a c (plainUnit b q t z F)
def blockFee (b s q r k a c : ℕ) (z : Count) (tag : ℕ → ℕ → Bool) (F : Next) :=
  let t := k+a+c
  let line := fun i => F (z.next q t i 0) 0
  if t≥7 then Frame.columnSum largeBase (overflow b s k a c largeBase) t line
  else if k=0 then Frame.columnSum Paths.base
    (FastRows.markValue b s 4 k a c FastRows.base).toNat t (fun i => line i / (radix b:ℚ))
  else mixCost b s q r k a c z tag F
def togetherPay :=
  Mode.together o f tag (ordinaryPay b o.count.k r F) (extraPay b o.count.k F)
def result (s : ℕ) := Frame.combo b (f.atoms s) true (togetherPay o f tag F r)

theorem ordinaryCase (s : ℕ) (hs : s ≤ 4) (hk : o.count.k ≠ 0) (ht : f.active.card < 7) :
    result o f tag F r s = blockFee b s (Fintype.card H) r o.count.k
      (Fintype.card f.Early) (Fintype.card f.Late) o.count tag F := by
  have he : togetherPay o f tag F r = Mode.together o f tag
      (regular b o.count.k r F) (extra b F) := by
    funext h i n flags
    simp only [togetherPay,Mode.together,Mode.merged,Mode.fees,fees,Mode.rebate,ordinaryPay,
      extraPay,not_le.mpr ht,hk,false_or,if_false]
  rw [result,he,togetherEq,blockFee,← f.totalCard o]
  simp only [not_le.mpr ht,hk,if_false]
  rw [mixCost,← f.mainCard o,show f.atoms s =
    fun m j => profiles s m _ _ _ (f.split j) from funext (f.profile s)]
  have t := f.totalCard o
  rw [← f.mainCard o] at t
  rw [t]
  exact Frame.mixTotal b s _ _ _ f.split hs (by omega)
    (fun h => hitUnit b (Fintype.card H) r _ o.count (tag _) F (if h=0 then 0 else 1))
    (plainUnit b (Fintype.card H) _ o.count F)

theorem flat {l : ℕ → H → List Atom} {V : ℕ → Frame.Reward} (G : Frame.Reward)
    (h0 : V 0 = G) (h1 : ∀ i n flags, V 1 i n flags = 2 * G i n flags) :
    Frame.combo b l true V = Frame.activeBill b (l 2) G := by
  have e (m : ℕ) : Frame.activeBill b (l m) (V 1) = 2 * Frame.activeBill b (l m) G := by
    rw [Frame.activeBill,Frame.activeBill,mul_sum]
    apply sum_congr rfl
    intro x _
    rw [h1]; ring
  rw [Frame.combo,if_pos rfl,h0,e,e]
  ring

theorem grossCase (s : ℕ) (hs : s ≤ 4) (h : validTag o.count.k tag)
    (ht : f.active.card ≥ 7) (hq : Fintype.card H ≤ 28) :
    result o f tag F r s = blockFee b s (Fintype.card H) r o.count.k
      (Fintype.card f.Early) (Fintype.card f.Late) o.count tag F := by
  let line := fun i => F (o.count.next (Fintype.card H) f.active.card i 0) 0
  have tg (i : ℕ) := h f.active.card i (.inl ht)
  rw [result,flat (Frame.grossPay line),blockFee,← f.totalCard o]
  · simp only [ht,if_true]
    rw [show f.atoms s 2 = _ from f.profile s 2]
    have t := f.totalCard o
    rw [← f.mainCard o] at t
    have u := card_le_univ f.active
    unfold line
    rw [← f.mainCard o,t]
    exact Frame.grossTotal b s _ _ _ f.split hs (by omega) _
  · funext i n flags
    simp [togetherPay,Mode.together,Mode.merged,Mode.fees,fees,ordinaryPay,extraPay,ht,
      Frame.grossPay,line]
  · intro i n flags
    simp [togetherPay,Mode.together,Mode.merged,Mode.fees,fees,Mode.rebate,ordinaryPay,extraPay,
      ht,tg,Frame.grossPay,line]

theorem clearCase (s : ℕ) (hs : s ≤ 4) (h : validTag o.count.k tag)
    (ht : f.active.card < 7) (hk : o.count.k = 0) :
    result o f tag F r s = blockFee b s (Fintype.card H) r o.count.k
      (Fintype.card f.Early) (Fintype.card f.Late) o.count tag F := by
  let line := fun i => F (o.count.next (Fintype.card H) f.active.card i 0) 0 / (radix b:ℚ)
  let G : Frame.Reward := fun i n _ => (n:ℚ) * line i
  have tg (i : ℕ) := h f.active.card i (.inr (.inl hk))
  rw [result,flat G,blockFee,← f.totalCard o]
  · simp only [not_le.mpr ht,if_false,if_pos hk]
    rw [show f.atoms s 2 = _ from f.profile s 2]
    have t := f.totalCard o
    rw [← f.mainCard o] at t
    have eq (l : f.Act → List Atom) : Frame.activeBill b l G =
        Frame.activeBill b l (Frame.slotPay 4 line) := by
      apply sum_congr rfl
      intro z _
      have he : Paths.keep b l 4 z := by
        intro j
        simp [gate,markAllowed]
      simp only [Frame.slotPay,he,if_true,G]
    rw [eq]
    unfold line
    rw [← f.mainCard o,t]
    exact Frame.slotTotal b s _ _ _ f.split hs 4 (by constructor <;> decide) (by omega) _
  · funext i n flags
    simp [togetherPay,Mode.together,Mode.merged,Mode.fees,fees,ordinaryPay,extraPay,not_le.mpr ht,hk,G,line]
    ring
  · intro i n flags
    simp [togetherPay,Mode.together,Mode.merged,Mode.fees,fees,Mode.rebate,ordinaryPay,extraPay,
      not_le.mpr ht,hk,tg,G,line]
    ring

theorem blockResult (s : ℕ) (hs : s ≤ 4) (h : validTag o.count.k tag)
    (hq : Fintype.card H ≤ 28) :
    result o f tag F r s = blockFee b s (Fintype.card H) r o.count.k
      (Fintype.card f.Early) (Fintype.card f.Late) o.count tag F := by
  by_cases ht : 7 ≤ f.active.card
  · exact grossCase o f tag F r s hs h ht hq
  by_cases hk : o.count.k = 0
  · exact clearCase o f tag F r s hs h (by omega) hk
  exact ordinaryCase o f tag F r s hs hk (by omega)
#print axioms blockResult
end
end Short2755.Primary.RootGame.Alias29.Reentry
