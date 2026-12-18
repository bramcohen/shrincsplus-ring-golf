import Uniform2754OutsideTripleDepleteProbe
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 25000

variable {n : ℕ} {k : Fin 3} {t : ℕ} {r : Ticket} {a : Bucket n}

def DenseNeeds (k : Fin 3) (t : ℕ) (r : Ticket) (a : Bucket n)
    (S : Finset (Fin n)) (b p : ℕ) :=
  ∀ z, b ≤ z → z < 40 → ∃ e ∈ tokens, DenseHits z e ∧ (p=0 ∨ ¬ DenseHits (p-1) e) ∧
    ∃ h ∈ S, At k t r e (a h)

/-- Keeping the previous probe even after a nontrivial jump is sound
because any surviving witness that also hits that probe would have
beaten the maximizer. -/
theorem denseGreedy {S : Finset (Fin n)} {b p : ℕ}
    (h : DenseNeeds k t r a S b p) (hb : b < 40) :
    ∃ e ∈ tokens, (DenseHits b e ∧ (p=0 ∨ ¬ DenseHits (p-1) e)) ∧
      ∃ i ∈ S, At k t r e (a i) ∧ DenseNeeds k t r a (S.erase i) (denseJump e) (b+1) := by
  let A := tokens.toFinset.filter fun e =>
    (DenseHits b e ∧ (p=0 ∨ ¬ DenseHits (p-1) e)) ∧ ∃ i ∈ S, At k t r e (a i)
  have ne : A.Nonempty := by
    obtain ⟨e,u,q,w,l⟩ := h b le_rfl hb
    exact ⟨e,mem_filter.mpr ⟨List.mem_toFinset.mpr u,⟨q,w⟩,l⟩⟩
  obtain ⟨e,he,top⟩ := exists_max_image A denseJump ne
  obtain ⟨u,g,i,m,q⟩ := mem_filter.mp he
  have old := List.mem_toFinset.mp u
  refine ⟨e,old,g,i,m,q,?_⟩
  intro z l v
  obtain ⟨d,wd,hd,fd,y,my,wy⟩ := h z (g.1.2.le.trans l) v
  have up := hd.2
  have diff : y ≠ i := by
    rintro rfl
    have eq := one old wd q wy
    rw [eq] at l
    exact up.not_ge l
  refine ⟨d,wd,hd,Or.inr ?_,y,mem_erase.mpr ⟨diff,my⟩,wy⟩
  rw [Nat.add_sub_cancel]
  intro earlier
  have v := top d (mem_filter.mpr ⟨List.mem_toFinset.mpr wd,⟨earlier,fd⟩,y,my,wy⟩)
  omega

def denseCandidates (b p : ℕ) :=
  (tokens.filter fun e => decide (DenseHits b e)).toFinset.filter fun e => p=0 ∨ ¬ DenseHits (p-1) e

theorem denseMem {e : Token} {b p : ℕ} :
    e ∈ denseCandidates b p ↔ e ∈ tokens ∧ DenseHits b e ∧ (p=0 ∨ ¬ DenseHits (p-1) e) := by
  simp [denseCandidates,and_assoc]

def densePending (k : Fin 3) (t : ℕ) (r : Ticket) (S : Finset (Fin n))
    (L : History n) (b p : ℕ) (a : Bucket n) :=
  realizes k t r L a ∧ DenseNeeds k t r a S b p

variable {W : Bucket n → ℚ}

theorem denseExpand (nn : ∀ a, 0 ≤ W a)
    (S : Finset (Fin n)) (L : History n) (b p : ℕ) (hb : b < 40) :
    mass W (densePending k t r S L b p) ≤ ∑ e ∈ denseCandidates b p, ∑ i ∈ S,
      mass W (densePending k t r (S.erase i) ((e,i)::L) (denseJump e) (b+1)) := by
  unfold mass
  simp_rw [sum_comm (s:=S) (t:=univ)]
  rw [sum_comm (s:=denseCandidates b p) (t:=univ)]
  apply sum_le_sum
  intro a _
  split
  · rename_i h
    obtain ⟨e,u,g,i,m,x,y⟩ := denseGreedy h.2 hb
    have hx : densePending k t r (S.erase i) ((e,i)::L) (denseJump e) (b+1) a := by
      refine ⟨?_,y⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl|l
      · exact x
      exact h.1 z l
    apply le_trans _ (single_le_sum (fun _ _ => sum_nonneg
      (fun _ _ => ite_nonneg (nn a) le_rfl)) (denseMem.mpr ⟨u,g⟩))
    apply le_trans _ (single_le_sum (fun _ _ => ite_nonneg (nn a) le_rfl) m)
    rw [if_pos hx]
  exact sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => ite_nonneg (nn a) le_rfl))

#print axioms denseExpand
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
