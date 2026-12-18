import Uniform2754OutsideTripleInteriorWidth
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Narrow
open Finset Contacts Batch _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 25000

def Hits (w b : ℕ) (e : Token) : Prop :=
  lower e < (wholeStart b:ℤ)+w ∧ b < wholeJump e
instance (w b : ℕ) (e : Token) : Decidable (Hits w b e) := by unfold Hits; infer_instance

theorem wide {w b : ℕ} {e : Token} (le : w ≤ 37) (h : Hits w b e) : WholeHits b e :=
  ⟨by have := h.1;omega,h.2⟩

variable {k : Fin 3} {t n : ℕ} {a : Bucket n} {r : Ticket}

private def byTime (f : FrameOf) (p : Tapes (Fin n)) (t m : ℕ) (z : ℤ) :=
  ∃ i, i < m ∧ i < 45-t ∧ ∃ x v, f.marker p (t+1) i x v ∧ FrameOf.covers i x m z

private theorem probe (d : repair t k n a r) (ht : t≤27) (hn : n ≤ 28)
    {b : ℕ} (hb : b<62) :
    ∃ z, (wholeStart b:ℤ) ≤ z ∧ z < (wholeStart b:ℤ)+width n t ∧
      byTime (firstFrame k r t) (Event.tapes k a) t 10 z := by
  let f := firstFrame k r t
  let p := Event.tapes k a
  have joined : Contacts.Joined p (45-t) (t+1) f.site :=
    d.1.resolve_right (fun e => d.2 (Or.inr e))
  have miss : ¬Visited p (t+1) f.site := fun e => d.2 (Or.inl e)
  have lw : width n t ≤ 37 := (testCheck ⟨n,by omega⟩ ⟨t,by omega⟩).1
  have top : (wholeStart b:ℤ)+width n t ≤ size 10 := by change _ ≤ 1024; unfold wholeStart;omega
  have u : 10 ≤ 45-t := by omega
  by_contra bad
  apply Wave.noRun (p:=p) (f:=f) (l:=wholeStart b) (h:=10) (t:=t+1)
    (Fintype.card_fin n).le (capCheck ⟨n,by omega⟩) (by omega) (by omega)
    (show width n t ≤ 2049 by omega) (by
      rw [show 46-(t+1+10)=35-t by omega]
      exact (testCheck ⟨n,by omega⟩ ⟨t,by omega⟩).2)
  intro z zl zu
  rw [show 46-(t+1)=45-t by omega]
  exact (f.frontier p (t+1) joined miss 10 u z (by omega) (zu.trans_le top)).resolve_left
    (by
      rintro ⟨i,ii,more⟩
      exact bad ⟨z,zl,zu,i,ii,ii.trans_le u,more⟩)

theorem hitAt {w b : ℕ} {e : Token} {z : ℤ}
    (l : (wholeStart b:ℤ) ≤ z) (u : z < (wholeStart b:ℤ)+w)
    (cv : FrameOf.covers e.1 e.2 10 z) : Hits w b e := by
  rw [FrameOf.covers,show 10-e.1-1=9-e.1 by omega] at cv
  refine ⟨cv.1.trans_lt u,?_⟩
  have hh := l.trans_lt cv.2
  have hh' : wholeStart b < reach e := by unfold reach; unfold size at hh; exact_mod_cast hh
  unfold wholeStart at hh'
  unfold wholeJump
  omega

theorem wholeCover (d : repair t k n a r) (ht : t≤27) (hn : n ≤ 28)
    {b : ℕ} (hb : b<62) :
    ∃ e ∈ tokens, Hits (width n t) b e ∧ ∃ h, At k t r e (a h) := by
  obtain ⟨z,l,u,i,ii,ti,x,v,mk,cv⟩ := probe d ht hn hb
  have age := originAge mk
  have nonneg := mk.1
  have lim := mk.2.1
  unfold size at lim
  have eq := Int.toNat_of_nonneg nonneg
  refine ⟨(i,x.toNat),(mem_tokens _).mpr ⟨ii,?_⟩,hitAt l u ?_,v,by dsimp;omega,age,?_⟩
  · change x.toNat ≤ 2^i
    exact_mod_cast (eq.le.trans lim)
  · simpa only [eq] using cv
  · dsimp only; rw [eq]; exact mk.2.2

def WholeNeeds (k : Fin 3) (t : ℕ) (r : Ticket) (a : Bucket n)
    (S : Finset (Fin n)) (b p : ℕ) :=
  ∀ z, b ≤ z → z < 62 → ∃ e ∈ tokens, Hits (width n t) z e ∧ (p=0 ∨ ¬ Hits (width n t) (p-1) e) ∧
    ∃ h ∈ S, At k t r e (a h)

/-- Keeping the previous probe even after a nontrivial jump is sound
because any surviving witness that also hits that probe would have
beaten the maximizer. -/
theorem wholeGreedy {S : Finset (Fin n)} {b p : ℕ}
    (h : WholeNeeds k t r a S b p) (hb : b < 62) :
    ∃ e ∈ tokens, (Hits (width n t) b e ∧ (p=0 ∨ ¬ Hits (width n t) (p-1) e)) ∧
      ∃ i ∈ S, At k t r e (a i) ∧ WholeNeeds k t r a (S.erase i) (wholeJump e) (b+1) := by
  let A := tokens.toFinset.filter fun e =>
    (Hits (width n t) b e ∧ (p=0 ∨ ¬ Hits (width n t) (p-1) e)) ∧ ∃ i ∈ S, At k t r e (a i)
  have ne : A.Nonempty := by
    obtain ⟨e,u,q,w,l⟩ := h b le_rfl hb
    exact ⟨e,mem_filter.mpr ⟨List.mem_toFinset.mpr u,⟨q,w⟩,l⟩⟩
  obtain ⟨e,he,top⟩ := exists_max_image A wholeJump ne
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

def wholeCandidates (w b p : ℕ) :=
  (tokens.filter fun e => decide (Hits w b e)).toFinset.filter fun e => p=0 ∨ ¬ Hits w (p-1) e

theorem wholeMem {e : Token} {w b p : ℕ} :
    e ∈ wholeCandidates w b p ↔ e ∈ tokens ∧ Hits w b e ∧ (p=0 ∨ ¬ Hits w (p-1) e) := by
  simp [wholeCandidates,and_assoc]

def wholePending (k : Fin 3) (t : ℕ) (r : Ticket) (S : Finset (Fin n))
    (L : History n) (b p : ℕ) (a : Bucket n) :=
  realizes k t r L a ∧ WholeNeeds k t r a S b p

variable {W : Bucket n → ℚ}

theorem wholeExpand (nn : ∀ a, 0 ≤ W a)
    (S : Finset (Fin n)) (L : History n) (b p : ℕ) (hb : b < 62) :
    mass W (wholePending k t r S L b p) ≤ ∑ e ∈ wholeCandidates (width n t) b p, ∑ i ∈ S,
      mass W (wholePending k t r (S.erase i) ((e,i)::L) (wholeJump e) (b+1)) := by
  unfold mass
  simp_rw [sum_comm (s:=S) (t:=univ)]
  rw [sum_comm (s:=wholeCandidates (width n t) b p) (t:=univ)]
  apply sum_le_sum
  intro a _
  split
  · rename_i h
    obtain ⟨e,u,g,i,m,x,y⟩ := wholeGreedy h.2 hb
    have hx : wholePending k t r (S.erase i) ((e,i)::L) (wholeJump e) (b+1) a := by
      refine ⟨?_,y⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl|l
      · exact x
      exact h.1 z l
    apply le_trans _ (single_le_sum (fun _ _ => sum_nonneg
      (fun _ _ => ite_nonneg (nn a) le_rfl)) (wholeMem.mpr ⟨u,g⟩))
    apply le_trans _ (single_le_sum (fun _ _ => ite_nonneg (nn a) le_rfl) m)
    rw [if_pos hx]
  exact sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => ite_nonneg (nn a) le_rfl))

#print axioms wholeExpand
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Narrow
