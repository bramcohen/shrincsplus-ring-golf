import Uniform2754OutsideTripleInteriorRoot
import Uniform2754OutsideTripleInteriorSpan
import Uniform2754OutsideTripleOwnerRoute
import Uniform2754OutsideTripleInteriorGuard
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Interior.Schedule
open Finset Contacts Batch Tensor Function Window
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 22000
variable {n j : ℕ} {k : Fin 3} {r : Ticket} {W : Bucket n → ℚ} {e : Token}
variable (S : Schedule n)

def duration (j c : ℕ) := min 11 (max 7 (43-j-c))

def unit (u v : ℕ) : ℚ := 1 / ((2:ℚ)^(u+v-11)-1)

private theorem arithmetic {u v : ℕ} (lo : 9 ≤ u) (hi : u ≤ 11) (lv : 7 ≤ v) (hv : v ≤ 11) :
    (↑(ceiling (2^u) * ceiling (2^v)) : ℚ) / ↑(2^(u+v)/2049 : ℕ) = unit u v := by
  interval_cases u <;> interval_cases v <;> norm_num [ceiling,unit]

theorem deepLocal (supported : S.Supported k r W) (pre : ∀ i, ∀ s∈S.times i, s<j)
    (hj : j ≤ 27) (mem : e ∈ tokens) (i : Fin n) :
    Repair.Local k j r W i e (unit (S.span (j+e.1) i) (duration j e.1)) := by
  let u := S.span (j+e.1) i
  let v := duration j e.1
  obtain ⟨lo,hi⟩ : 9 ≤ u ∧ u ≤ 11 := S.interval _ _
  have hc := ((mem_tokens _).mp mem).1
  have lv : 7 ≤ v := by unfold v duration; omega
  have hv : v ≤ 11 := by unfold v duration;omega
  have endp : j+1+e.1+v ≤ 44 := by unfold v duration;omega
  intro a
  have nn (x) := supported.nn (update a i x)
  by_cases can : ∃ d, W d ≠ 0 ∧ At k j r e (d i)
  · obtain ⟨d,wd,hit⟩ := can
    have live := S.room mem hit (supported.seen d wd i) (pre i)
    by_cases start : u ≤ j+1+e.1
    · let s := j+1+e.1-u
      have eq : j+1+e.1 = s+u := by unfold s;omega
      rw [←arithmetic lo hi lv hv]
      refine Bridge.price (s:=s) (k:=k) (by omega) (by omega) _ ?_ _ nn ?_
      · intro x y hx hy
        rw [←eq]
        exact FrameOf.siteUnique hx.2.2 hy.2.2
      intro x y fix
      apply supported.stable a i x y fix.1.2.1 (Bridge.later fix 44 (by omega) le_rfl)
      intro z hz
      have room' : z+u ≤ j+e.1 := live z hz
      exact Bridge.bridgeVisit fix (by omega) z (S.limit i z hz) (by omega)
    have no (z : ℕ) (hz : z ∈ S.times i) : False := by
      have room' : z+u ≤ j+e.1 := live z hz
      omega
    have eu : u=11 := by
      unfold u span
      split_ifs with h₁ h₂
      · exact False.elim (no _ (mem_filter.mp h₁).2.2)
      · exact False.elim (no _ (mem_filter.mp h₂).2.2)
      rfl
    have ev : v=11 := by unfold v duration;omega
    have pos : 0 < Event.width k*2^(j+1+e.1+11)/2049 := by
      have width : 16 ≤ Event.width k := by fin_cases k <;> decide +kernel
      have le := Nat.mul_le_mul width (Nat.pow_le_pow_right (by decide : 0<2) (show 11 ≤ j+1+e.1+11 by omega))
      exact lt_of_lt_of_le (by decide : 0 < 16*2^11/2049) (Nat.div_le_div_right le)
    refine (Owner.charge (At k j r e) (Owner.fixed k (j+1+e.1+11)) _ nn ?_ pos
      (Owner.count k (by omega)) (Owner.upperDeep k r)).trans ?_
    · intro x y fix
      exact supported.stable _ _ _ _ fix.1 (Owner.later fix 44 (by omega) le_rfl)
        (fun z hz => False.elim (no z hz))
    apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun x _ => nn x)
    change _ ≤ unit u v
    rw [eu,ev,show unit 11 11 = 1/2047 by norm_num [unit],
      div_le_div_iff₀ (Nat.cast_pos.mpr pos) (by norm_num),one_mul]
    have age : 6 ≤ k.val+(j+e.1) := by have := hit.2.1;omega
    rw [show j+1+e.1 = j+e.1+1 by omega]
    exact_mod_cast Owner.shortRoot k ⟨j+e.1,by omega⟩ age
  have p : 0 ≤ unit u v := by rw [←arithmetic lo hi lv hv];positivity
  refine le_trans (b:=0) (sum_nonpos ?_) (mul_nonneg p (sum_nonneg fun x _ => nn x))
  intro x _
  split
  · rename_i hx
    exact (Classical.byContradiction fun nz =>
      can ⟨update a i x,nz,by simpa only [update_self] using hx⟩ : W (update a i x) = 0).le
  exact le_rfl

#print axioms deepLocal
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Interior.Schedule
