import Uniform2754OutsideTripleOwnerSingle
import Uniform2754OutsideTripleInteriorMark
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Interior
open Finset Contacts Batch Tensor Function Window Window.Owner
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 24000
variable {n t b : ℕ} {k : Fin 3} {r : Ticket} {L : List (Mark n)}

theorem stableMarks (ok : ∀ m ∈ L, valid m ∧ t < m.u) (hb : b≤1) (ht : t≤26)
    (a : Bucket n) (i : Fin n)
    (sep : ∀ m ∈ L, m.i = i → t+8+b < m.u+m.c)
    (x y : Ticket) (h : fixed k (t+10+b) x y) :
    cost k r L (update a i x) = cost k r L (update a i y) := by
  have eq : tag k x = tag k y :=
    Prod.ext (later h 44 (by omega) le_rfl) (congrArg (fun z => z.2.1) h.1)
  have d : tag k ∘ update a i x = tag k ∘ update a i y := by
    funext l
    by_cases e : l=i
    · subst l; simp only [comp_apply,update_self,eq]
    simp only [comp_apply,update_of_ne e]
  unfold cost
  rw [d]
  apply congrArg Masks.ind
  apply propext
  refine and_congr Iff.rfl (forall_congr' fun m => imp_congr_right fun hm => ?_)
  by_cases e : m.i = i
  · obtain ⟨⟨c,_,u⟩,_⟩ := ok m hm
    have s := sep m hm e
    have pos := later h (m.u+1+m.c) (by omega) (by omega)
    simp only [e,update_self,At,pos]
  simp only [update_of_ne e]

theorem markLocal (ok : ∀ m ∈ L, valid m ∧ t < m.u) (hb : b≤1) (ht : t≤26)
    (i : Fin n) : Repair.Local k t r (cost k r L) i (0,b) (1/(511+512*(b:ℚ))) := by
  intro a
  have nn (x : Ticket) : 0 ≤ cost k r L (update a i x) := indNN _
  by_cases can : ∃ x, At k t r (0,b) x ∧ cost k r L (update a i x) ≠ 0
  · obtain ⟨x,hx,h⟩ := can
    have z : holds k r L (update a i x) := by
      by_contra no
      simp [cost,Masks.ind,no] at h
    have sep (m) (hm : m ∈ L) (e : m.i = i) : t+8+b < m.u+m.c := by
      obtain ⟨⟨c,y,_⟩,after⟩ := ok m hm
      have w := z m hm
      rw [e,update_self] at w
      exact lt_of_not_ge fun bad => pairNo after bad c hb y hx w
    have pos : 0 < Event.width k*2^(t+10+b)/2049 := by
      have lo : 16 ≤ Event.width k := by fin_cases k <;> decide +kernel
      have u := Nat.mul_le_mul lo (Nat.pow_le_pow_right (by decide : 0<2) (show 10 ≤ t+10+b by omega))
      exact lt_of_lt_of_le (by decide : 0 < 16*2^10/2049) (Nat.div_le_div_right u)
    refine (Window.Owner.charge (At k t r (0,b)) (fixed k (t+10+b)) _ nn
      (stableMarks ok hb ht a i sep) pos (count k (by omega)) (upperSingle hb k r)).trans ?_
    apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun x _ => nn x)
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr pos) (by positivity),one_mul]
    exact_mod_cast arith k ⟨t,by omega⟩ ⟨b,by omega⟩ hx.2.1
  refine le_trans (b:=0) (sum_nonpos ?_) (mul_nonneg (by positivity) (sum_nonneg fun x _ => nn x))
  intro x _
  split
  · rename_i hx
    exact (Classical.byContradiction fun h => can ⟨x,hx,h⟩ : cost k r L (update a i x) = 0).le
  exact le_rfl

#print axioms markLocal
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Interior
