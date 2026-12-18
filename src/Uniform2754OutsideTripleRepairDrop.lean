import Uniform2754OutsideTripleRepairDropTable
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 25000

theorem dropStep (b : ℕ) (s : Bool) (hb : b < 12) :
    (∑ e ∈ candidates b s, (dropFee (keep b e) (jump e):ℚ)) * (30/2048) ≤ dropFee s b := by
  have z := dropTable ⟨b,hb⟩ s
  change 30 * (tokens.map (dropDue b s)).sum ≤ 2048 * dropFee s b at z
  have h := (Nat.mul_le_mul_left 30 (sumList tokens (dropDue b s))).trans z
  unfold dropDue at h
  rw [←sum_filter] at h
  rw [←mul_div_assoc,div_le_iff₀ (by norm_num : (0:ℚ)<2048),mul_comm _ 30,mul_comm _ 2048]
  unfold candidates
  exact_mod_cast h

variable {n : ℕ} {k : Fin 3} {t : ℕ} {r : Ticket}
variable {W : Bucket n → ℚ}
structure Drop (k : Fin 3) (t : ℕ) (r : Ticket) (W : Bucket n → ℚ) (d : ℕ) where
  C : History n → ℚ
  base : ∀ {S L}, Available S L → mass W (realizes k t r L) ≤ C L
  row : ∀ {S L}, Available S L → ∀ e ∈ tokens, ∀ b, b ≠ d → b < 24 → Hits b e →
    (∑ i ∈ S, C ((e,i)::L)) ≤ 30/2048 * C L

theorem dropBound {d : ℕ} (nn : ∀ a, 0 ≤ W a) (P : Drop k t r W d) (hd : d < 12)
    (b : ℕ) (s : Bool) {S : Finset (Fin n)} {L : History n} (ok : Available S L) :
    (scale:ℚ) * mass W (pending k t r S L b s) ≤ (dropFee s b:ℚ) * P.C L := by
  let Q : Band k t r W (d+1) 24 :=
    ⟨P.C,P.base,fun ok e u b l h hit => P.row ok e u b (by omega) h hit⟩
  suffices ∀ m, d ≤ b+m → (scale:ℚ) * mass W (pending k t r S L b s) ≤
      (dropFee s b:ℚ) * P.C L from this d (by omega)
  intro m
  induction m generalizing b s S L with
  | zero =>
    intro h
    have pos : 0 ≤ P.C L := le_trans (sum_nonneg
      (fun a _ => ite_nonneg (nn a) le_rfl)) (P.base ok)
    have tail (j : ℕ) (s : Bool) (l : d < j) :
        (scale:ℚ) * mass W (pending k t r S L j s) ≤ (fee s j:ℚ) * P.C L :=
      continueBand le_rfl nn Q fee (fun s _ h => done s h) payStep j s ok l
    by_cases past : d < b
    · exact (tail b s past).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (below s b)) pos)
    have eq : b=d := by omega
    subst b
    apply le_trans _ ((tail (d+1) false (by omega)).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (dropPrices ⟨d,hd⟩ s).1) pos))
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    unfold mass
    apply sum_le_sum
    intro a _
    split
    · rename_i f
      have q : pending k t r S L (d+1) false a := by
        refine ⟨f.1,?_⟩
        intro z l u
        obtain ⟨e,m,x,_,y⟩ := f.2 z (by omega) u
        exact ⟨e,m,x,Or.inl rfl,y⟩
      rw [if_pos q]
    exact ite_nonneg (nn a) le_rfl
  | succ m ih =>
    intro h
    by_cases doneNow : d ≤ b
    · exact ih b s ok (by omega)
    have hb : b < 24 := by omega
    have pos : 0 ≤ P.C L := le_trans (sum_nonneg
      (fun a _ => ite_nonneg (nn a) le_rfl)) (P.base ok)
    apply le_trans (mul_le_mul_of_nonneg_left (expand nn S L b s hb) (Nat.cast_nonneg _))
    apply le_trans _ (mul_le_mul_of_nonneg_right (dropStep b s (by omega)) pos)
    rw [mul_sum,mul_assoc,sum_mul]
    apply sum_le_sum
    intro e he
    obtain ⟨u,g⟩ := mem_filter.mp he
    have tok := List.mem_toFinset.mp u
    apply le_trans _ (mul_le_mul_of_nonneg_left (P.row ok e tok b (by omega) hb g.1) (Nat.cast_nonneg _))
    rw [mul_sum,mul_sum]
    apply sum_le_sum
    intro i hi
    have gt := g.1.2
    exact ih (jump e) (keep b e) (.add ok hi tok) (by omega)

theorem far {d : ℕ} (nn : ∀ a, 0 ≤ W a) (P : Drop k t r W d) (hd : d < 12) (ht : t < 44) (hn : n ≤ 28) :
    mass W (fun a => repair t k n a r) ≤ (1144/1000000)*P.C [] := by
  have x := dropBound nn P hd 0 false .start
  have pos : 0 ≤ P.C [] := le_trans (sum_nonneg
    (fun a _ => ite_nonneg (nn a) le_rfl)) (P.base .start)
  have z : (dropFee false 0:ℚ) ≤ (scale:ℚ)*(1144/1000000) := by decide +kernel
  apply le_of_mul_le_mul_left _ (by unfold scale; positivity : (0:ℚ)<scale)
  rw [←mul_assoc]
  refine le_trans ?_ (x.trans (mul_le_mul_of_nonneg_right z pos))
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  unfold mass
  apply sum_le_sum
  intro a _
  split
  · rename_i h
    rw [if_pos (show pending k t r univ [] 0 false a from
      ⟨by simp [realizes],first h ht hn⟩)]
  exact ite_nonneg (nn a) le_rfl

#print axioms far
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
