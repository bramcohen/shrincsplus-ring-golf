import Uniform2754OrdinaryHistoryArrivalCut
import Alias29ContactsPairSweep
import Alias29ContactsDrawAll
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.History2754Arrival
open Contacts Paths Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 13000
variable {H X : Type} [Fintype H] [DecidableEq H] {p : X → Path} {u b k : ℕ} {key : X → Fin u}
    {w : Path} {Z : H → Finset X} {M : H → ℚ} {g : H → Status} {z B : ℚ}

theorem needSize : ∀ i,∀ d : Mask,
    (needMask i d).card = i.toNat + (d.filter (fun j => j ≠ 3)).card := by decide +kernel

theorem needPower (i : Bool) (r : ℚ) :
    ∑ d : Mask, r^(needMask i d).card = r^i.toNat * ((1+r)^3*2) := by
  let f := fun j : Fin 4 => if j ≠ 3 then r else 1
  have s (d : Mask) : r^(needMask i d).card = r^i.toNat * ∏ j ∈ d, f j := by
    rw [needSize,pow_add,←prod_const,prod_filter]
  simp_rw [s]
  rw [←mul_sum,←powerset_univ,←prod_one_add,Fin.prod_univ_four]
  simp only [f,if_pos (show (0 : Fin 4) ≠ 3 by decide),
    if_pos (show (1 : Fin 4) ≠ 3 by decide),if_pos (show (2 : Fin 4) ≠ 3 by decide),
    if_neg (by simp : ¬(3 : Fin 4) ≠ 3)]
  ring

omit [DecidableEq H] [Fintype H] in
theorem quoteBound (hB : 0 ≤ B) (d : Mask) (mark : Marks H)
    {F : (H → Status) → ℚ} (cap : ∀ x,F x ≤ B)
    (r : H → Choice) (t : H → Fin (radix b)) :
    quoteWord b d F g mark r t ≤ B := by
  have : Nonempty (Fin (radix b)) := ⟨⟨0,(Paths.limits b).1⟩⟩
  have one (P : Fin (radix b) → Prop) : avg (fun i => Masks.ind (P i)) ≤ 1 := by
    rw [← avgConst (A:=Fin (radix b)) 1]
    apply avgMono
    intro i
    unfold Masks.ind
    split <;> norm_num
  unfold quoteWord
  apply le_trans (mul_le_mul_of_nonneg_left (cap _) (nonnegAvg _))
  exact (mul_le_mul_of_nonneg_right (one _) hB).trans (by rw [one_mul])

def keepFee (u b k : ℕ) (f : Fin 4 → Bool) (mark : Marks H) (Q : Quotes H)
    (i s : Bool) (g : H → Status) :=
  ∑ d : Mask,jointSum g u b f (needMask i d) mark
    (kept (b:=b) k (needMask i d) g
      (quoteWord b d (Q (b+1) (pending d) (paid s d)) g mark)) / (radix b:ℚ)^Fintype.card H

theorem advance16 (hu : Width u) (old : ∀ j,History p key w (Z j) b (M j) (g j))
    (hq : Fintype.card H ≤ 28) (hB : 0 ≤ B) (f : Fin 4 → Bool) (mark : Marks H)
    (Q : Quotes H) (i s : Bool) (cap : ∀ l h v,Q (b+1) l h v ≤ B) :
    advanceFee u b f mark Q i s g ≤ keepFee u b 16 f mark Q i s g + B*(7/(10:ℚ)^16) := by
  unfold advanceFee keepFee
  have h (d : Mask) := cut16 (m:=needMask i d) hu old hq hB f mark
    (quoteBound (g:=g) (b:=b) hB d mark (cap (pending d) (paid s d)))
  apply le_trans (sum_le_sum (s:=univ) (fun d _ => h d))
  rw [sum_add_distrib,←mul_sum,needPower,mul_assoc]
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ hB
  cases i <;> norm_num

theorem advanceCut (hu : Width u) (old : ∀ j,History p key w (Z j) b (M j) (g j))
    (hq : Fintype.card H ≤ 28) (hB : 0 ≤ B) (f : Fin 4 → Bool) (mark : Marks H)
    (Q : Quotes H) (i s : Bool) (cap : ∀ l h v,Q (b+1) l h v ≤ B) (hz : 1 ≤ z) :
    advanceFee u b f mark Q i s g ≤ keepFee u b k f mark Q i s g +
      B*((1+z/32)^28/z^k)*((49/256:ℚ)^i.toNat*((1+49/256:ℚ)^3*2)) := by
  unfold advanceFee keepFee
  have h (d : Mask) := (truncation (k:=k) (m:=needMask i d) hu old hz hB f mark
    (quoteBound (g:=g) (b:=b) hB d mark (cap (pending d) (paid s d)))).trans
      (add_le_add le_rfl (bound28 hq hz hB))
  apply le_trans (sum_le_sum (s:=univ) (fun d _ => h d))
  rw [sum_add_distrib,←mul_sum,needPower]

#print axioms advanceCut
#print axioms needPower
#print axioms advance16
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.History2754Arrival
