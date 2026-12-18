import Uniform2754OutsideTripleDepleteChain
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 25000

variable {n : ℕ} {k : Fin 3} {t : ℕ} {r : Ticket} {a : Bucket n}

def Blocked (k : Fin 3) (t : ℕ) (r : Ticket) (x : Ticket) (z : ℕ) :=
  ∃ e ∈ tokens, DenseHits z e ∧ At k t r e x

def Clear (k : Fin 3) (t : ℕ) (r : Ticket) (v : Bucket n) (B : Finset (Fin n)) (z : ℕ) :=
  ∀ i ∈ B, ¬ Blocked k t r (v i) z

variable {v : Bucket n} {B F : Finset (Fin n)}

def OmitNeeds (v : Bucket n) (F B : Finset (Fin n)) (k : Fin 3) (t : ℕ) (r : Ticket) (a : Bucket n)
    (S : Finset (Fin n)) (b p : ℕ) :=
  ∀ z, b ≤ z → z < 40 → Clear k t r v B z → ∃ e ∈ tokens, DenseHits z e ∧ (p=0 ∨ ¬ DenseHits (p-1) e) ∧
    ∃ h ∈ S \ F, At k t r e (a h)

/-- Keeping the previous probe even after a nontrivial jump is sound
because any surviving witness that also hits that probe would have
beaten the maximizer. -/
theorem omitGreedy {S : Finset (Fin n)} {b p : ℕ}
    (h : OmitNeeds v F B k t r a S b p) (hb : b < 40) (clear : Clear k t r v B b) :
    ∃ e ∈ tokens, (DenseHits b e ∧ (p=0 ∨ ¬ DenseHits (p-1) e)) ∧
      ∃ i ∈ S \ F, At k t r e (a i) ∧ OmitNeeds v F B k t r a (S.erase i) (denseJump e) (b+1) := by
  let A := tokens.toFinset.filter fun e =>
    (DenseHits b e ∧ (p=0 ∨ ¬ DenseHits (p-1) e)) ∧ ∃ i ∈ S \ F, At k t r e (a i)
  have ne : A.Nonempty := by
    obtain ⟨e,u,q,w,l⟩ := h b le_rfl hb clear
    exact ⟨e,mem_filter.mpr ⟨List.mem_toFinset.mpr u,⟨q,w⟩,l⟩⟩
  obtain ⟨e,he,top⟩ := exists_max_image A denseJump ne
  obtain ⟨u,g,i,m,q⟩ := mem_filter.mp he
  have old := List.mem_toFinset.mp u
  refine ⟨e,old,g,i,m,q,?_⟩
  intro z l hz good
  obtain ⟨d,wd,hd,fd,y,my,wy⟩ := h z (g.1.2.le.trans l) hz good
  have up := hd.2
  have diff : y ≠ i := by
    rintro rfl
    have eq := one old wd q wy
    rw [eq] at l
    exact up.not_ge l
  refine ⟨d,wd,hd,Or.inr ?_,y,mem_sdiff.mpr ⟨mem_erase.mpr ⟨diff,(mem_sdiff.mp my).1⟩,(mem_sdiff.mp my).2⟩,wy⟩
  rw [Nat.add_sub_cancel]
  intro earlier
  have v := top d (mem_filter.mpr ⟨List.mem_toFinset.mpr wd,⟨earlier,fd⟩,y,my,wy⟩)
  omega

def omitPending (v : Bucket n) (F B : Finset (Fin n)) (k : Fin 3) (t : ℕ) (r : Ticket) (S : Finset (Fin n))
    (L : History n) (b p : ℕ) (a : Bucket n) :=
  realizes k t r L a ∧ OmitNeeds v F B k t r a S b p

variable {W : Bucket n → ℚ}

theorem omitExpand (nn : ∀ a, 0 ≤ W a)
    (S : Finset (Fin n)) (L : History n) (b p : ℕ) (hb : b < 40) (clear : Clear k t r v B b) :
    mass W (omitPending v F B k t r S L b p) ≤ ∑ e ∈ denseCandidates b p, ∑ i ∈ S \ F,
      mass W (omitPending v F B k t r (S.erase i) ((e,i)::L) (denseJump e) (b+1)) := by
  unfold mass
  simp_rw [sum_comm (s:=S \ F) (t:=univ)]
  rw [sum_comm (s:=denseCandidates b p) (t:=univ)]
  apply sum_le_sum
  intro a _
  split
  · rename_i h
    obtain ⟨e,u,g,i,m,x,y⟩ := omitGreedy h.2 hb clear
    have hx : omitPending v F B k t r (S.erase i) ((e,i)::L) (denseJump e) (b+1) a := by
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

#print axioms omitExpand
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
