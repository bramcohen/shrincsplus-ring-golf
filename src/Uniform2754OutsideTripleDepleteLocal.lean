import Uniform2754OutsideTripleDepleteNear
import Uniform2754OutsideTripleRepairAge
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
noncomputable section
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option maxHeartbeats 3000000
set_option maxRecDepth 25000

variable {n : ℕ} {k : Fin 3} {t : ℕ} {r : Ticket} {W : Bucket n → ℚ}

/-- The charge for all markers except the common parent is below 1.75
units. Do not inflate the cost of the common parent by the reserve. -/
def deepTokens := (denseCandidates 0 0).erase (0,0)

theorem denseRoot : (0,0) ∈ denseCandidates 0 0 := by
  refine denseMem.mpr ⟨(mem_tokens _).mpr ?_,?_,Or.inl rfl⟩ <;> decide +kernel

theorem deepUnits :
    (∑ e ∈ deepTokens, (denseFee (denseJump e) 1:ℚ)) * (30/2048) ≤
      (scale:ℚ)*(7/8192) := by
  have h := densePay 0 0 (by decide) le_rfl (by decide +kernel)
  rw [←sum_erase_add _ _ denseRoot] at h
  have z : denseFee (denseJump (0,0)) 1 = scale := by decide +kernel
  rw [z,add_mul] at h
  have suff : (denseFee 0 0:ℚ) ≤ (scale:ℚ)*(7/8192) + scale*(30/2048) := by decide +kernel
  exact le_of_add_le_add_right (h.trans suff)

def opening (k : Fin 3) (t : ℕ) (r : Ticket) (W : Bucket n → ℚ) (e : Token) :=
  ∑ i : Fin n, mass W (densePending k t r (univ.erase i) [(e,i)] (denseJump e) 1)

theorem singletonPrice (nn : ∀ a, 0 ≤ W a) (P : DenseBudget k t r W)
    (e : Token) (he : e ∈ denseCandidates 0 0) :
    (scale:ℚ)*opening k t r W e ≤
      (denseFee (denseJump e) 1:ℚ)*((30/2048)*P.C []) := by
  obtain ⟨u,⟨l,g⟩,_⟩ := denseMem.mp he
  have lo : lower e < 512 := by
    change lower e < (0:ℤ)+37 at l
    omega
  apply le_trans _ (mul_le_mul_of_nonneg_left (P.row .start e u lo) (Nat.cast_nonneg _))
  unfold opening
  rw [mul_sum,mul_sum]
  apply sum_le_sum
  intro i hi
  exact denseContinue nn P _ _ (.add .start hi u) g

theorem rootSplit (nn : ∀ a, 0 ≤ W a) (P : DenseBudget k t r W)
    (ht : t < 44) (hn : n ≤ 28) :
    mass W (fun a => repair t k n a r) ≤
      (7/8192)*P.C [] + ∑ i : Fin n,mass W (realizes k t r [((0,0),i)]) := by
  have pos : 0 ≤ P.C [] := le_trans (sum_nonneg
    (fun a _ => ite_nonneg (nn a) le_rfl)) (P.base .start)
  have first : mass W (fun a => repair t k n a r) ≤
      mass W (densePending k t r univ [] 0 0) := by
    unfold mass
    apply sum_le_sum
    intro a _
    split
    · rename_i h
      have v : DenseNeeds k t r a univ 0 0 := by
        intro z _ u
        obtain ⟨e,mem,hit,i,a⟩ := denseCover h ht hn u
        exact ⟨e,mem,hit,Or.inl rfl,i,mem_univ _,a⟩
      have hx : densePending k t r univ [] 0 0 a := ⟨by simp [realizes],v⟩
      rw [if_pos hx]
    exact ite_nonneg (nn a) le_rfl
  apply le_trans (first.trans (denseExpand nn univ [] 0 0 (by decide)))
  change (∑ e ∈ denseCandidates 0 0,opening k t r W e) ≤ _
  rw [←sum_erase_add _ _ denseRoot]
  apply add_le_add
  · apply le_of_mul_le_mul_left _ (by unfold scale; positivity : (0:ℚ)<scale)
    rw [←mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_right deepUnits pos)
    rw [mul_sum,mul_assoc,sum_mul]
    exact sum_le_sum fun e he => singletonPrice nn P e (mem_erase.mp he).2
  unfold opening mass
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro a _
  split
  · rename_i h
    rw [if_pos h.1]
  exact ite_nonneg (nn a) le_rfl
end
noncomputable section
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option maxHeartbeats 2100000
set_option maxRecDepth 20000
variable {n : ℕ} {k : Fin 3} {t : ℕ} {r : Ticket} {W : Bucket n → ℚ}

/-- Retain support restrictions for the near branch when accounting for
a depleted marker supply. Only left-half markers need a budget. -/
structure LeftDepletion (k : Fin 3) (t : ℕ) (r : Ticket) (W : Bucket n → ℚ) (Q : ℕ) where
  C : History n → ℚ
  base : ∀ {S L}, Available S L → mass W (realizes k t r L) ≤ C L
  row : ∀ {S L}, Available S L → ∀ e ∈ tokens, lower e < 512 →
    (∑ i ∈ S, C ((e,i)::L)) ≤ ((Q-L.length:ℕ):ℚ)/2048 * C L

def LeftDepletion.budget {Q : ℕ} (P : LeftDepletion k t r W Q) (nn : ∀ a, 0 ≤ W a) :
    DenseBudget k t r W where
  C L := reserve (Q-L.length) * P.C L
  base := by
    intro S L ok
    have pos : 0 ≤ P.C L := le_trans (sum_nonneg
      (fun a _ => ite_nonneg (nn a) le_rfl)) (P.base ok)
    exact (P.base ok).trans (le_mul_of_one_le_left pos (reserve_ge _))
  row := by
    intro S L ok e he lo
    have pos : 0 ≤ P.C L := le_trans (sum_nonneg
      (fun a _ => ite_nonneg (nn a) le_rfl)) (P.base ok)
    simp only [List.length_cons,←mul_sum,←Nat.sub_sub]
    apply le_trans (mul_le_mul_of_nonneg_left (P.row ok e he lo) (zero_le_one.trans (reserve_ge _)))
    rw [mul_left_comm,←mul_assoc,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (reserve_step (Q-L.length)) pos

theorem depletedNear {Q : ℕ} {q : ℚ} (nn : ∀ a,0 ≤ W a)
    (P : LeftDepletion k t r W Q)
    (cheap : (∑ i : Fin n,mass W (realizes k t r [((0,0),i)])) ≤ (q/2048)*P.C [])
    (room : (7/4)*reserve Q + q ≤ 32)
    (ht : t < 44) (hn : n ≤ 28) :
    mass W (fun a => repair t k n a r) ≤ 1/64 * P.C [] := by
  have pos : 0 ≤ P.C [] := le_trans (sum_nonneg
    (fun a _ => ite_nonneg (nn a) le_rfl)) (P.base .start)
  apply (rootSplit nn (P.budget nn) ht hn).trans
  refine le_trans (add_le_add (le_refl _) cheap) ?_
  change 7/8192*(reserve Q * P.C []) + q/2048*P.C [] ≤ _
  rw [←mul_assoc,←add_mul]
  apply mul_le_mul_of_nonneg_right _ pos
  linarith only [room]

theorem tierRoom :
    ((7/4)*reserve 32 + 30 ≤ 32) ∧
    ((7/4)*reserve 34 + 59/2 ≤ 32) ∧
    ((7/4)*reserve 36 + 143/5 ≤ 32) ∧
    ((7/4)*reserve 37 + 55/2 ≤ 32) := by decide +kernel
end
noncomputable section
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 20000
variable {n : ℕ} {k : Fin 3} {t : ℕ} {r : Ticket} {W : Bucket n → ℚ}

/-- Heterogeneous per-label rates can be padded to include at least one
unit each. Each already assigned label then saves at least one unit. -/
theorem erasePrices (p : Fin n → ℚ) (lo : ∀ i,1/2048 ≤ p i)
    {S : Finset (Fin n)} {L : History n} (ok : Available S L) :
    (∑ i ∈ S,p i) + (L.length:ℚ)/2048 ≤ ∑ i,p i := by
  induction ok with
  | start => simp
  | @add S L i e prev hi _ ih =>
    rw [List.length_cons,Nat.cast_succ]
    rw [←sum_erase_add S p hi] at ih
    linarith only [ih,lo i]

theorem depletedRow (nn : ∀ a,0 ≤ W a) {q : ℚ} {e : Token}
    {S : Finset (Fin n)} {L : History n} (ok : Available S L)
    (p : Fin n → ℚ) (total : (∑ i ∈ S, p i) ≤ q)
    (localPrice : ∀ i, Local k t r W i e (p i)) :
    (∑ i ∈ S,mass W (realizes k t r ((e,i)::L))) ≤ q * mass W (realizes k t r L) := by
  refine le_trans (sum_le_sum fun i hi => localized ok hi (localPrice i)) ?_
  rw [←sum_mul]
  exact mul_le_mul_of_nonneg_right total (sum_nonneg fun a _ => ite_nonneg (nn a) le_rfl)

def PaddedRates (k : Fin 3) (t : ℕ) (r : Ticket) (W : Bucket n → ℚ) (Q : ℕ) :=
  ∀ e ∈ tokens, lower e < 512 →
    ∃ p : Fin n → ℚ, (∀ i,1/2048 ≤ p i) ∧ (∑ i,p i) ≤ (Q:ℚ)/2048 ∧
      ∀ i, Local k t r W i e (p i)

def localDepletion {Q : ℕ} (nn : ∀ a, 0 ≤ W a) (rates : PaddedRates k t r W Q) :
    LeftDepletion k t r W Q where
  C L := mass W (realizes k t r L)
  base _ := le_rfl
  row {S L} ok e u lo := by
    obtain ⟨p,hp,price,localPrice⟩ := rates e u lo
    refine depletedRow nn ok p ?_ localPrice
    have a := (erasePrices p hp ok).trans price
    have b : (Q:ℚ) ≤ ((Q-L.length:ℕ):ℚ)+L.length := by
      exact_mod_cast (show Q ≤ (Q-L.length)+L.length by omega)
    linarith only [a,b]

theorem heterogeneousNear {Q : ℕ} {q : ℚ} (nn : ∀ a,0 ≤ W a)
    (rates : PaddedRates k t r W Q)
    (root : ∃ p : Fin n → ℚ, (∑ i,p i) ≤ q/2048 ∧ ∀ i, Local k t r W i (0,0) (p i))
    (room : (7/4)*reserve Q + q ≤ 32)
    (ht : t < 44) (hn : n ≤ 28) :
    mass W (fun a => repair t k n a r) ≤ 1/64 * ∑ a,W a := by
  obtain ⟨p,price,localPrice⟩ := root
  have h := depletedNear nn (localDepletion nn rates)
    (depletedRow nn .start p price localPrice) room ht hn
  simpa only [localDepletion,show mass W (realizes k t r []) = ∑ a,W a by simp [mass,realizes]] using h
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
