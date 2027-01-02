import Uniform2754OutsideTripleInteriorGrouped
import Uniform2754OutsideStoredInteriorWidth
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Narrow
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 25000
section
open Finset Contacts Batch _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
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

open Finset Contacts Batch Interior.Schedule
open _root_.Alias29.Digest (Ticket)
open scoped Classical
variable {n : ℕ} {k : Fin 3} {t : ℕ} {r : Ticket} {a : Bucket n}
variable {W : Bucket n → ℚ}

private theorem facts {S : Finset (Fin n)} {L : History n} (ok : Available S L) :
    S.card+L.length = n ∧ ∀ x ∈ L, x.1 ∈ tokens := by
  induction ok with
  | start => simp
  | @add S L i e h m u ih =>
    refine ⟨?_,?_⟩
    · rw [card_erase_of_mem m,List.length_cons]
      have := card_pos.mpr (show S.Nonempty from ⟨i,m⟩)
      omega
    intro x hx
    rcases List.mem_cons.mp hx with rfl|mem
    · exact u
    exact ih.2 x mem

private theorem advance {b : ℕ} {L : History n} {e : Token} (hp : PrefixPaid L b)
    (hit : WholeHits b e) (i : Fin n) : PrefixPaid ((e,i)::L) (wholeJump e) := by
  intro z hz
  by_cases past : z < b
  · obtain ⟨x,m,h⟩ := hp z past
    exact ⟨x,List.mem_cons_of_mem _ m,h⟩
  have l := hit.1
  have u : wholeStart b ≤ wholeStart z := by unfold wholeStart; omega
  exact ⟨(e,i),List.mem_cons_self,show WholeHits z e from ⟨by omega,hz⟩⟩

structure GroupBudget (k : Fin 3) (t : ℕ) (r : Ticket) (W : Bucket n → ℚ) where
  C : History n → ℚ
  base : ∀ {S L}, Available S L → mass W (realizes k t r L) ≤ C L
  row : ∀ {S L}, Available S L → ∀ {c l E}, Cluster t c l E →
    (∑ e∈E,∑ i∈S,C ((e,i)::L)) ≤ rate n t L.length (c,0) * C L

structure GroupTable (n t : ℕ) where
  price : ℕ → ℕ → ℕ → ℚ
  nn : ∀ d b p, 0 ≤ price d b p
  close : ∀ d b p, d ≤ n → 4 ≤ d → 62 ≤ b → 1 ≤ price d b p
  step : ∀ d b p, d < n → b < 62 → p ≤ b →
    1 ≤ price d b p ∨
    ∀ (A : ℚ) (g : Token → ℚ), 0 ≤ A → (∀ e ∈ tokens, 0 ≤ g e) →
      (∀ {c l E}, Cluster t c l E → (∑ e∈E,g e) ≤ rate n t d (c,0) * A) →
      (∑ e∈wholeCandidates (width n t) b p,price (d+1) (wholeJump e) (b+1) * g e) ≤ price d b p * A

theorem groupBill (P : GroupBudget k t r W)
    (T : GroupTable n t) (ht : t ≤ 27) (hn : n ≤ 28) (nn : ∀ a, 0 ≤ W a) :
    mass W (fun a => rest t k n a r) ≤ T.price 0 0 0 * P.C [] := by
  let U := fun a => if rest t k n a r then W a else 0
  have un : ∀ a, 0 ≤ U a := fun a => ite_nonneg (nn a) le_rfl
  have aux (m b p : ℕ) {S : Finset (Fin n)} {L : History n} (ok : Available S L)
      (lb : S.card ≤ m) (paid : PrefixPaid L b) (hp : p ≤ b) :
      mass U (wholePending k t r S L b p) ≤ T.price L.length b p * P.C L := by
    induction m using Nat.strong_induction_on generalizing b p S L with
    | h m ih =>
      have size := (facts ok).1
      have pos : 0 ≤ P.C L := le_trans (sum_nonneg
        (fun a _ => ite_nonneg (nn a) le_rfl)) (P.base ok)
      by_cases stop : 1 ≤ T.price L.length b p
      · apply le_trans _ ((P.base ok).trans (le_mul_of_one_le_left pos
          stop))
        unfold mass
        apply sum_le_sum
        intro a _
        split
        · rename_i u
          rw [if_pos u.1]
          dsimp [U]
          split
          · exact le_rfl
          exact nn a
        exact ite_nonneg (nn a) le_rfl
      by_cases done : 62 ≤ b ∨ S.card=0
      · apply le_trans _ (mul_nonneg (T.nn _ _ _) pos)
        apply sum_nonpos
        intro a _
        split
        · rename_i u
          dsimp [U]
          split
          · rename_i h
            by_cases endp : 62 ≤ b
            · have four := interiorFour h (by omega) u.1 (facts ok).2
                (fun i => paid (1+8*i.val) (by omega))
              exact False.elim (stop (T.close _ _ _ (by omega) four endp))
            obtain ⟨_,_,_,_,i,hi,_⟩ := u.2 b le_rfl (by omega)
            have := card_pos.mpr (show S.Nonempty from ⟨i,hi⟩)
            omega
          exact le_rfl
        exact le_rfl
      apply le_trans (wholeExpand un S L b p (by omega))
      have gn (e : Token) (he : e ∈ tokens) : 0 ≤ ∑ i∈S,P.C ((e,i)::L) := by
        apply sum_nonneg
        intro i hi
        exact le_trans (sum_nonneg (fun a _ => ite_nonneg (nn a) le_rfl)) (P.base (.add ok hi he))
      have step := (T.step L.length b p (by omega) (by omega) hp).resolve_left stop
      apply le_trans _ (step _ _ pos gn (P.row ok))
      apply sum_le_sum
      intro e he
      obtain ⟨v,hit,_⟩ := wholeMem.mp he
      have le : width n t ≤ 37 := (testCheck ⟨n,by omega⟩ ⟨t,by omega⟩).1
      rw [mul_sum]
      apply sum_le_sum
      intro i hi
      exact ih (m-1) (by omega) _ _ (.add ok hi v) (by rw [card_erase_of_mem hi]; omega)
        (advance paid (wide le hit) i) hit.2
  apply le_trans _ (aux n 0 0 .start (by simp) (by intro z hz;omega) le_rfl)
  unfold mass
  apply sum_le_sum
  intro a _
  split
  · rename_i h
    have d := h.1
    have rep : repair t k n a r := ⟨d.1.1 _ d.2.1,d.2.2.1⟩
    have pend : wholePending k t r univ [] 0 0 a := by
      refine ⟨by simp [realizes],?_⟩
      intro z _ u
      obtain ⟨e,mem,hit,i,q⟩ := wholeCover rep ht hn u
      exact ⟨e,mem,hit,Or.inl rfl,i,mem_univ _,q⟩
    rw [if_pos pend]
    exact (if_pos h).symm.le
  exact ite_nonneg (un _) le_rfl

#print axioms groupBill
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Narrow
