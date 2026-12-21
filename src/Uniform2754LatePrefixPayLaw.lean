import Uniform2754LatePrefixChild
import Uniform2754LatePrefixNewPrice

/-! Cancel the cost of each newly activated lane against its old
account and divide by two for every exposed bit. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


namespace Prefix
variable {t : ℕ} {u : Frame n j} {D : Finset (Fin n)} {p : ℚ} {μ : Fin n → ℕ}
variable {q : Tariff n j} {w v : Sample n j} {i : Fin n}

variable {l r : List (Fin n)}

private theorem normalize_bits (a : ℕ) (b : Bool) :
    (1/2 : ℚ) * (1/2)^(a + 2*b.toNat) =
      (1/2)^a * (1/(if b then 8 else 2)) := by
  rw [pow_add]
  cases b <;> norm_num <;> ring

theorem pay_law (P H J old used fresh p r f raw : ℚ) (a : ℕ) (b : Bool)
    (wait direct : ℕ) (hp : 0 ≤ P) (hr : 0 ≤ p*r) (hn : 0 ≤ fresh) (hf : 0 ≤ f)
    (pay : J ≤ H * ((1/2)^(a+2*b.toNat) * (used * raw)))
    (balance : fresh * used = old * ((wait:ℚ) * direct)) :
    (P * (1/2) * J) * (p*r*fresh*f) ≤
      P * (p * old * (H * (1/2)^a *
        ((wait:ℚ)/(if b then 8 else 2) * (raw * direct * (r*f))))) := by
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left pay (mul_nonneg hp (by norm_num))) (mul_nonneg (mul_nonneg hr hn) hf)) ?_
  apply le_of_eq
  calc
    _ = P * p * H * ((1/2) * (1/2)^(a+2*b.toNat)) * raw * (fresh*used) * r * f := by ring
    _ = _ := by rw [normalize_bits,balance]; ring

set_option maxHeartbeats 400000 in
theorem child_pay (z : Stable k q t u μ p D) (hw : w.hit q t u)
    (g : Legal k w.x w.y w.tr) (hj : j < 44) (le : t ≤ j) (l : List (Fin n))
    (f : State → ℚ) (nn : ∀ s, 0 ≤ f s) :
    Frame.allowance (childFrame k t u μ p D l w) f ≤
      probability u.P * (u.factor * (probability (history u.H) *
        (1/2)^(active k w.x w.y w.tr t).card *
        Choice.cost (previous w.x t) (rowFor k n j) t (resetAt k t u)
          (observed k w.x w.y w.tr t) μ l rankPrice f (w.pick k t))) := by
  have facts := z.localFacts w hw
  let s := resetAt k t u
  let b := rebate (rowFor k n j) t s
  have center : s.center = (active k w.x w.y w.tr t).card := by
    unfold s resetAt State.reset; split <;> exact facts.core.center
  have pend : s.pending = queued w.tr t := state_pending g facts.core.counts.reset center
  have balance := facts.disc.account g le
    (A:=waived k w.x w.y w.tr t b) (fun _ m => (waived_spec g b m).2.1)
  rw [release_product g] at balance
  have pay := new_price z hw g hj le
  dsimp only at pay
  rw [busy_size g] at pay
  have turn : probability (w.targetCut t u.P) = probability u.P * (1/2) :=
    turnExact z.target (by omega) _
  have move := picked_move g le center pend
  simp only [Frame.allowance,childFrame,weight,turn,facts.paid,Choice.cost,Plan.cost,
    Plan.mass_eq,Sample.pick,picked,Draw.weight,resume]
  unfold Choice.move picked at move
  dsimp only at move
  rw [move,pend]
  simp only [nextRank,nextDiscount,nextMarks]
  have marks : (resetAt k t u).marks = u.state.marks := by
    unfold resetAt State.reset; split <;> rfl
  rw [marks]
  apply pay_law (used:=∏ i ∈ newUses w.tr t, (owed k w.x w.y w.tr t D i : ℚ))
  · exact probNN _
  · exact nextRank_nn (k:=k) (t:=t) (u:=u) (μ:=μ) (l:=l) (w:=w) z.nn
  · exact prod_nonneg fun _ _ => Nat.cast_nonneg _
  · exact nn _
  · exact pay
  · exact balance

#print axioms child_pay
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
