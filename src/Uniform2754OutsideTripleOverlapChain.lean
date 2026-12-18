import Uniform2754OutsideTripleDepleteWholeTable
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Units
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 25000

variable {n : ℕ} {k : Fin 3} {t : ℕ} {r : Ticket} {a : Bucket n}

def Blocked (k : Fin 3) (t : ℕ) (r : Ticket) (x : Ticket) (z : ℕ) :=
  ∃ e ∈ tokens, WholeHits z e ∧ At k t r e x

def Clear (k : Fin 3) (t : ℕ) (r : Ticket) (v : Bucket n) (B : Finset (Fin n)) (z : ℕ) :=
  ∀ i ∈ B, ¬ Blocked k t r (v i) z

variable {v : Bucket n} {B F : Finset (Fin n)}

def OmitNeeds (reserve : ℕ) (v : Bucket n) (F B : Finset (Fin n)) (k : Fin 3) (t : ℕ) (r : Ticket) (a : Bucket n)
    (S : Finset (Fin n)) (b p : ℕ) :=
  ∀ z, b ≤ z → z+3*reserve < 62 → Clear k t r v B z → ∃ e ∈ tokens, WholeHits z e ∧ (p=0 ∨ ¬ WholeHits (p-1) e) ∧
    ∃ h ∈ S \ F, At k t r e (a h)

/-- Keeping the previous probe even after a nontrivial jump is sound
because any surviving witness that also hits that probe would have
beaten the maximizer. -/
theorem omitGreedy {reserve : ℕ} {S : Finset (Fin n)} {b p : ℕ}
    (h : OmitNeeds reserve v F B k t r a S b p) (hb : b+3*reserve < 62) (clear : Clear k t r v B b) :
    ∃ e ∈ tokens, (WholeHits b e ∧ (p=0 ∨ ¬ WholeHits (p-1) e)) ∧
      ∃ i ∈ S \ F, At k t r e (a i) ∧ OmitNeeds reserve v F B k t r a (S.erase i) (wholeJump e) (b+1) := by
  let A := tokens.toFinset.filter fun e =>
    (WholeHits b e ∧ (p=0 ∨ ¬ WholeHits (p-1) e)) ∧ ∃ i ∈ S \ F, At k t r e (a i)
  have ne : A.Nonempty := by
    obtain ⟨e,u,q,w,l⟩ := h b le_rfl hb clear
    exact ⟨e,mem_filter.mpr ⟨List.mem_toFinset.mpr u,⟨q,w⟩,l⟩⟩
  obtain ⟨e,he,top⟩ := exists_max_image A wholeJump ne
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

def omitPending (reserve : ℕ) (v : Bucket n) (F B : Finset (Fin n)) (k : Fin 3) (t : ℕ) (r : Ticket) (S : Finset (Fin n))
    (L : History n) (b p : ℕ) (a : Bucket n) :=
  realizes k t r L a ∧ OmitNeeds reserve v F B k t r a S b p

variable {W : Bucket n → ℚ}

theorem omitExpand {reserve : ℕ} (nn : ∀ a, 0 ≤ W a)
    (S : Finset (Fin n)) (L : History n) (b p : ℕ) (hb : b+3*reserve < 62) (clear : Clear k t r v B b) :
    mass W (omitPending reserve v F B k t r S L b p) ≤ ∑ e ∈ wholeCandidates b p, ∑ i ∈ S \ F,
      mass W (omitPending reserve v F B k t r (S.erase i) ((e,i)::L) (wholeJump e) (b+1)) := by
  unfold mass
  simp_rw [sum_comm (s:=S \ F) (t:=univ)]
  rw [sum_comm (s:=wholeCandidates b p) (t:=univ)]
  apply sum_le_sum
  intro a _
  split
  · rename_i h
    obtain ⟨e,u,g,i,m,x,y⟩ := omitGreedy h.2 hb clear
    have hx : omitPending reserve v F B k t r (S.erase i) ((e,i)::L) (wholeJump e) (b+1) a := by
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

def depth (k : Fin 3) (t : ℕ) (r x : Ticket) : ℕ :=
  if h : ∃ e ∈ tokens, At k t r e x then h.choose.1 else 9

def units (c : ℕ) : ℕ :=
  if c < 2 then 12 else if c = 2 then 6 else if c = 3 then 4 else if c < 6 then 2 else 1

def load (k : Fin 3) (t : ℕ) (r : Ticket) (v : Bucket n) (B : Finset (Fin n)) :=
  ∑ i ∈ B, units (depth k t r (v i))

variable {x : Ticket}

theorem depthEq {e : Token} (he : e ∈ tokens) (hit : At k t r e x) :
    depth k t r x = e.1 := by
  have h : ∃ e ∈ tokens, At k t r e x := ⟨e,he,hit⟩
  rw [depth,dif_pos h]
  exact congrArg Prod.fst (one (a:=fun _ : Fin 1 => x) (h:=0)
    h.choose_spec.1 he h.choose_spec.2 hit)

theorem weak {p j z : ℕ} {e : Token} (jp : j ≤ p) (pz : p ≤ z) (hz : WholeHits z e)
    (hp : p=0 ∨ ¬WholeHits (p-1) e) : j=0 ∨ ¬WholeHits (j-1) e := by
  by_cases zero : j=0
  · exact Or.inl zero
  right
  intro hj
  have h := hj.1
  unfold wholeStart at h
  apply (hp.resolve_left (by omega))
  exact ⟨by unfold wholeStart; omega, lt_of_le_of_lt (by omega) hz.2⟩

theorem width {b z : ℕ} (hb : b < 62) (hz : z < 62)
    (le : b+3 * units (depth k t r x) ≤ z)
    (hit : Blocked k t r x b) : ¬ Blocked k t r x z := by
  obtain ⟨e,u,h,v⟩ := hit
  rintro ⟨f,w,g,y⟩
  have eq := one (a:=fun _ : Fin 1 => x) (h:=0) u w v y
  subst f
  rw [depthEq u v] at le
  have l := h.1
  have a := g.2
  obtain ⟨c,j⟩ := e
  obtain ⟨cl,ju⟩ := (mem_tokens _).mp u
  change c < 10 at cl
  interval_cases c <;>
    norm_num [units,lower,reach,wholeStart,wholeJump,Geometry.size] at ju l a le <;> omega

#print axioms width
#print axioms omitExpand
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Units
