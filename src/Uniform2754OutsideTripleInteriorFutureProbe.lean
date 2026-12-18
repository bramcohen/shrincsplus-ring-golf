import Uniform2754OutsideTripleDepleteWholeProbe
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.InteriorFuture
open Finset Contacts Batch _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 25000

def short : List Token :=
  (List.range 6).flatMap fun i => (List.range (2^i+1)).map fun x => (i,x)
def mult (e : Token) : ℕ := if e.1=5 then 31 else 1
def group (e : Token) : Token :=
  (min 5 e.1,(e.2 + (2^(e.1-5))/2) / 2^(e.1-5))

theorem mem_short (e : Token) : e ∈ short ↔ e.1 < 6 ∧ e.2 ≤ 2^e.1 := by
  rcases e with ⟨i,x⟩
  simp [short,Nat.lt_succ_iff]

theorem original {e : Token} (he : e ∈ short) : e ∈ tokens := by
  obtain ⟨l,u⟩ := (mem_short _).mp he
  exact (mem_tokens _).mpr ⟨by omega,u⟩

theorem project {e : Token} {b : ℕ} (he : e ∈ tokens) (hit : WholeHits b e) :
    group e ∈ short ∧ WholeHits b (group e) := by
  rcases e with ⟨c,x⟩
  obtain ⟨h,u⟩ := (mem_tokens _).mp he
  change c < 10 at h
  rw [mem_short]
  by_cases lo : c ≤ 5
  · have eq : group (c,x) = (c,x) := by simp [group,min_eq_right lo,Nat.sub_eq_zero_of_le lo]
    rw [eq]
    exact ⟨⟨Nat.lt_succ_of_le lo,u⟩,hit⟩
  have hi : 6 ≤ c := by omega
  interval_cases c <;> norm_num [group,WholeHits,wholeStart,lower,size,wholeJump,reach] at u hit ⊢ <;> omega

def present (k : Fin 3) (t : ℕ) (r : Ticket) (e : Token) (x : Ticket) :=
  ∃ d ∈ tokens, group d = e ∧ At k t r d x
variable {k : Fin 3} {t n : ℕ} {a : Bucket n} {r : Ticket}

def seen (k : Fin 3) (t : ℕ) (r : Ticket) (L : History n) (a : Bucket n) :=
  ∀ z ∈ L, present k t r z.1 (a z.2)

theorem single {d e : Token} {x : Ticket} (p : present k t r d x) (q : present k t r e x) :
    d=e := by
  obtain ⟨u,h,rfl,f⟩ := p
  obtain ⟨v,l,rfl,g⟩ := q
  exact congrArg group (one (n:=1) (a:=fun _ => x) (h:=0) h l f g)

def WholeNeeds (k : Fin 3) (t : ℕ) (r : Ticket) (a : Bucket n)
    (S : Finset (Fin n)) (b p : ℕ) :=
  ∀ z, b ≤ z → z < 62 → ∃ e ∈ short, WholeHits z e ∧ (p=0 ∨ ¬ WholeHits (p-1) e) ∧
    ∃ h ∈ S, present k t r e (a h)

/-- Keeping the previous probe even after a nontrivial jump is sound
because any surviving witness that also hits that probe would have
beaten the maximizer. -/
theorem wholeGreedy {S : Finset (Fin n)} {b p : ℕ}
    (h : WholeNeeds k t r a S b p) (hb : b < 62) :
    ∃ e ∈ short, (WholeHits b e ∧ (p=0 ∨ ¬ WholeHits (p-1) e)) ∧
      ∃ i ∈ S, present k t r e (a i) ∧ WholeNeeds k t r a (S.erase i) (wholeJump e) (b+1) := by
  let A := short.toFinset.filter fun e =>
    (WholeHits b e ∧ (p=0 ∨ ¬ WholeHits (p-1) e)) ∧ ∃ i ∈ S, present k t r e (a i)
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
    have eq := single q wy
    rw [eq] at l
    exact up.not_ge l
  refine ⟨d,wd,hd,Or.inr ?_,y,mem_erase.mpr ⟨diff,my⟩,wy⟩
  rw [Nat.add_sub_cancel]
  intro earlier
  have v := top d (mem_filter.mpr ⟨List.mem_toFinset.mpr wd,⟨earlier,fd⟩,y,my,wy⟩)
  omega

def wholeCandidates (b p : ℕ) :=
  (short.filter fun e => decide (WholeHits b e)).toFinset.filter fun e => p=0 ∨ ¬ WholeHits (p-1) e

theorem wholeMem {e : Token} {b p : ℕ} :
    e ∈ wholeCandidates b p ↔ e ∈ short ∧ WholeHits b e ∧ (p=0 ∨ ¬ WholeHits (p-1) e) := by
  simp [wholeCandidates,and_assoc]

def wholePending (k : Fin 3) (t : ℕ) (r : Ticket) (S : Finset (Fin n))
    (L : History n) (b p : ℕ) (a : Bucket n) :=
  seen k t r L a ∧ WholeNeeds k t r a S b p

variable {W : Bucket n → ℚ}

theorem wholeExpand (nn : ∀ a, 0 ≤ W a)
    (S : Finset (Fin n)) (L : History n) (b p : ℕ) (hb : b < 62) :
    mass W (wholePending k t r S L b p) ≤ ∑ e ∈ wholeCandidates b p, ∑ i ∈ S,
      mass W (wholePending k t r (S.erase i) ((e,i)::L) (wholeJump e) (b+1)) := by
  unfold mass
  simp_rw [sum_comm (s:=S) (t:=univ)]
  rw [sum_comm (s:=wholeCandidates b p) (t:=univ)]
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
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.InteriorFuture
