import Uniform2754OutsideTripleRepairHalf
import Uniform2754OutsideTripleRepairPivot
import Uniform2754OutsideTripleLoadBandTable25
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
noncomputable section
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000

variable {n : ℕ} {k : Fin 3} {t : ℕ} {r : Ticket}
variable {W : Bucket n → ℚ}

structure LoadBand (Q : ℕ) (k : Fin 3) (t : ℕ) (r : Ticket) (W : Bucket n → ℚ) (lo hi : ℕ) where
  C : History n → ℚ
  base : ∀ {S L}, Available S L → mass W (realizes k t r L) ≤ C L
  row : ∀ {S L}, Available S L → ∀ e ∈ tokens, ∀ b, lo ≤ b → b < hi → Hits b e →
    (∑ i ∈ S, C ((e,i)::L)) ≤ (Q:ℚ)/2048 * C L

theorem continueLoadBand {Q : ℕ} {lo hi : ℕ} (hhi : hi ≤ 24)
    (nn : ∀ a, 0 ≤ W a) (P : LoadBand Q k t r W lo hi)
    (price : Bool → ℕ → ℕ)
    (finish : ∀ s b, hi ≤ b → price s b = scale)
    (priceStep : ∀ b s, b < hi →
      (∑ e ∈ candidates b s, (price (keep b e) (jump e):ℚ)) * ((Q:ℚ)/2048) ≤ price s b)
    (b : ℕ) (s : Bool) {S : Finset (Fin n)} {L : History n} (ok : Available S L) (low : lo ≤ b) :
    (scale:ℚ) * mass W (pending k t r S L b s) ≤ (price s b:ℚ) * P.C L := by
  suffices ∀ m, hi ≤ b+m → (scale:ℚ) * mass W (pending k t r S L b s) ≤
      (price s b:ℚ) * P.C L from this hi (by omega)
  intro m
  induction m generalizing b s S L with
  | zero =>
    intro h
    rw [finish s b (by omega)]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply le_trans _ (P.base ok)
    unfold mass
    apply sum_le_sum
    intro a _
    split
    · rename_i e
      rw [if_pos e.1]
    exact ite_nonneg (nn a) le_rfl
  | succ m ih =>
    intro h
    by_cases doneNow : hi ≤ b
    · exact ih b s ok low (by omega)
    have hb : b < 24 := by omega
    have pos : 0 ≤ P.C L := le_trans (sum_nonneg
      (fun a _ => ite_nonneg (nn a) le_rfl)) (P.base ok)
    apply le_trans (mul_le_mul_of_nonneg_left (expand nn S L b s hb) (Nat.cast_nonneg _))
    apply le_trans _ (mul_le_mul_of_nonneg_right (priceStep b s (by omega)) pos)
    rw [mul_sum,mul_assoc,sum_mul]
    apply sum_le_sum
    intro e he
    obtain ⟨u,g⟩ := mem_filter.mp he
    have tok := List.mem_toFinset.mp u
    apply le_trans _ (mul_le_mul_of_nonneg_left (P.row ok e tok b low (by omega) g.1) (Nat.cast_nonneg _))
    rw [mul_sum,mul_sum]
    apply sum_le_sum
    intro i hi
    have gt := g.1.2
    exact ih (jump e) (keep b e) (.add ok hi tok) (by omega) (by omega)

theorem loadStart {Q : ℕ} {c : ℚ} {lo hi : ℕ} (nn : ∀ a, 0 ≤ W a) (P : LoadBand Q k t r W lo hi)
    (ht : t < 44) (hn : n ≤ 28)
    (x : (scale:ℚ)*mass W (pending k t r univ [] lo false) ≤
      ((scale:ℚ)*c)*P.C []) :
    mass W (fun a => repair t k n a r) ≤ c*P.C [] := by
  apply le_of_mul_le_mul_left _ (by unfold scale; positivity : (0:ℚ)<scale)
  rw [←mul_assoc]
  refine le_trans ?_ x
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  unfold mass
  apply sum_le_sum
  intro a _
  split
  · rename_i h
    have v : Needs k t r a univ lo false := by
      intro z _ u
      obtain ⟨e,mem,hit,i,a⟩ := cover h ht hn u
      exact ⟨e,mem,hit,Or.inl rfl,i,mem_univ _,a⟩
    have hx : pending k t r univ [] lo false a := ⟨by simp [realizes],v⟩
    rw [if_pos hx]
  exact ite_nonneg (nn a) le_rfl


structure NearCost (Q : ℕ) (c : ℚ) where
  fee : Bool → ℕ → ℕ
  finish : ∀ s b, 12 ≤ b → fee s b = scale
  step : ∀ b s, b < 12 →
      (∑ e ∈ candidates b s, (fee (keep b e) (jump e):ℚ)) * ((Q:ℚ)/2048) ≤ fee s b
  price : (fee false 0:ℚ) ≤ (scale:ℚ)*c

theorem loadNear {Q : ℕ} {c : ℚ} (cost : NearCost Q c)
    (nn : ∀ a, 0 ≤ W a) (P : LoadBand Q k t r W 0 12)
    (ht : t < 44) (hn : n ≤ 28) :
    mass W (fun a => repair t k n a r) ≤ c*P.C [] := by
  have pos : 0 ≤ P.C [] := le_trans (sum_nonneg
    (fun a _ => ite_nonneg (nn a) le_rfl)) (P.base .start)
  have x := continueLoadBand (show 12 ≤ 24 by decide) nn P cost.fee cost.finish cost.step 0 false .start le_rfl
  exact loadStart nn P ht hn (x.trans (mul_le_mul_of_nonneg_right cost.price pos))
end
noncomputable section
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000
variable {n : ℕ} {k : Fin 3} {t : ℕ} {r : Ticket} {W : Bucket n → ℚ}

/-- Individual helper prices may vary with the probe and token. -/
def affordableQ (Q : ℕ) (k : Fin 3) (t : ℕ) (r : Ticket) (W : Bucket n → ℚ) (e : Token) :=
  ∃ p : Fin n → ℚ, (∀ i,0 ≤ p i) ∧ (∑ i,p i) ≤ (Q:ℚ)/2048 ∧
    ∀ i, Local k t r W i e (p i)

theorem poolRowQ {Q : ℕ} {S : Finset (Fin n)} {L : History n} {e : Token}
    (nn : ∀ a, 0 ≤ W a) (ok : Available S L) (price : affordableQ Q k t r W e) :
    (∑ i ∈ S, mass W (realizes k t r ((e,i)::L))) ≤
      (Q:ℚ)/2048 * mass W (realizes k t r L) := by
  obtain ⟨p,pos,cost,rate⟩ := price
  refine le_trans (sum_le_sum fun i hi => localized ok hi (rate i)) ?_
  rw [←sum_mul]
  exact mul_le_mul_of_nonneg_right
    ((sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun i _ _ => pos i)).trans cost)
    (sum_nonneg fun a _ => ite_nonneg (nn a) le_rfl)

def localHalfQ {Q : ℕ} {lo hi : ℕ} (nn : ∀ a, 0 ≤ W a)
    (rate : ∀ e ∈ tokens, ∀ b, lo ≤ b → b < hi → Hits b e → affordableQ Q k t r W e) :
    LoadBand Q k t r W lo hi where
  C L := mass W (realizes k t r L)
  base _ := le_rfl
  row ok e he b l h hit := poolRowQ nn ok (rate e he b l h hit)


def cost25 : NearCost 25 (1/64) where
  fee := load25Fee
  finish := load25Done
  step := by
    intro b s h
    simpa only [Nat.cast_ofNat] using load25Step b s h
  price := by decide +kernel

theorem near25 (nn : ∀ a, 0 ≤ W a) (P : LoadBand 25 k t r W 0 12)
    (ht : t < 44) (hn : n ≤ 28) :
    mass W (fun a => repair t k n a r) ≤ 1/64*P.C [] :=
  loadNear cost25 nn P ht hn
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
