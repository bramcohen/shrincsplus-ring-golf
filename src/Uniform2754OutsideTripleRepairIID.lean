import Uniform2754OutsideTripleRepairRows
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
open Finset Contacts Batch Tensor Returns
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000

theorem flat : ∀ k : Fin 3, ∀ t : Fin 45, 7 ≤ k.val+t.val →
    marginal k t.val ≤ (1:ℚ)/2048 := by decide +kernel

private theorem evalTag (k : Fin 3) (f : Unit → Ticket → ℚ) (z : Terminal) :
    massAt f (tag k) () z = avg (fun x => if tag k x=z then f () x else 0) := by
  unfold massAt
  congr 1
  funext x
  by_cases h : tag k x=z <;> simp only [h,if_true,if_false]

theorem terminal (k : Fin 3) {t : ℕ} (ht : t ≤ 19) (r : Ticket) :
    OneRate k t r (tag k) (1/2048*(2050/2048)) := by
  intro e h z
  rw [evalTag,evalTag]
  have lo := ((mem_tokens _).mp h).1
  have hi : t+1+e.1 ≤ 29 := by omega
  let Q (x : Site) := t+1+e.1 ≤ 45 ∧ 6 ≤ k.val+t+e.1 ∧
    (firstFrame k r t).atSite e.1 x (1024+e.2)
  have pos : 0 ≤ avg (fun x => if tag k x = z then (1:ℚ) else 0) := by
    unfold avg
    exact div_nonneg (sum_nonneg fun _ _ => ite_nonneg zero_le_one le_rfl) (Nat.cast_nonneg _)
  by_cases age : 6 ≤ k.val+t+e.1
  · have eq (x : Ticket) : At k t r e x = Q ((Event.path k x).site (t+1+e.1)) := rfl
    simp only [eq]
    refine le_trans (sparsePoint k hi Q (fun _ _ a b => FrameOf.siteUnique a.2.2 b.2.2) z) ?_
    apply mul_le_mul_of_nonneg_right _ pos
    exact mul_le_mul_of_nonneg_right
      (flat k ⟨t+1+e.1,by omega⟩ (by dsimp;omega)) (by norm_num)
  have no (x : Ticket) : ¬ At k t r e x := fun a => age a.2.1
  simp only [Masks.ind,no,if_false,ite_self,avgConst]
  exact mul_nonneg (by norm_num) pos

variable {n : ℕ}

theorem withTerminal (k : Fin 3) (r : Ticket) {t : ℕ} (ht : t ≤ 19) (hn : n ≤ 28)
    (F : (Fin n → Terminal) → ℚ) (pos : ∀ z, 0 ≤ F z) :
    mass (fun a => F (tag k ∘ a)) (fun a => repair t k n a r) ≤
      (678/1000000) * ∑ a : Bucket n, F (tag k ∘ a) := by
  apply weighted (terminal k ht r) F pos hn (by omega) (by norm_num)
  have e : (n:ℚ) ≤ 28 := by exact_mod_cast hn
  linarith

#print axioms withTerminal
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
