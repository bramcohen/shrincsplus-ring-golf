import Uniform2754OutsideTripleRepairGreedy
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000

def candidates (b : ℕ) (s : Bool) := tokens.toFinset.filter (active b s)

theorem sumList (l : List Token) (f : Token → ℕ) :
    ∑ e ∈ l.toFinset, f e ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons e l ih =>
    rw [List.toFinset_cons,List.map_cons,List.sum_cons]
    by_cases h : e ∈ l.toFinset
    · rw [insert_eq_of_mem h]
      omega
    rw [sum_insert h]
    omega

theorem payStep (b : ℕ) (s : Bool) (hb : b < 24) :
    (∑ e ∈ candidates b s, (fee (keep b e) (jump e):ℚ)) * (30/2048) ≤ fee s b := by
  have z := table ⟨b,hb⟩ s
  change 30 * (tokens.map (due b s)).sum ≤ 2048 * fee s b at z
  have h := (Nat.mul_le_mul_left 30 (sumList tokens (due b s))).trans z
  unfold due at h
  rw [←sum_filter] at h
  rw [←mul_div_assoc,div_le_iff₀ (by norm_num : (0:ℚ)<2048),mul_comm _ 30,mul_comm _ 2048]
  unfold candidates
  exact_mod_cast h

abbrev History (n : ℕ) := List (Token × Fin n)

/-- No two requests use the same physical ticket in this cone. -/
inductive Available {n : ℕ} : Finset (Fin n) → History n → Prop where
  | start : Available univ []
  | add {S L i e} : Available S L → i ∈ S → e ∈ tokens → Available (S.erase i) ((e,i)::L)

variable {n : ℕ} {k : Fin 3} {t : ℕ} {r : Ticket}
def realizes (k : Fin 3) (t : ℕ) (r : Ticket) (L : History n) (a : Bucket n) :=
  ∀ z ∈ L, At k t r z.1 (a z.2)

def mass (W : Bucket n → ℚ) (P : Bucket n → Prop) :=
  ∑ a, if P a then W a else 0

/-- The weight may include a prefix, additional misses, rank comparisons
and a terminal guard. Row bounds must hold for that same continuation. -/
structure Budget (k : Fin 3) (t : ℕ) (r : Ticket) (W : Bucket n → ℚ) where
  C : History n → ℚ
  base : ∀ {S L}, Available S L → mass W (realizes k t r L) ≤ C L
  row : ∀ {S L}, Available S L → ∀ e ∈ tokens,
    (∑ i ∈ S, C ((e,i)::L)) ≤ 30/2048 * C L

def pending (k : Fin 3) (t : ℕ) (r : Ticket) (S : Finset (Fin n))
    (L : History n) (b : ℕ) (s : Bool) (a : Bucket n) :=
  realizes k t r L a ∧ Needs k t r a S b s

variable {W : Bucket n → ℚ}

theorem expand (nn : ∀ a, 0 ≤ W a)
    (S : Finset (Fin n)) (L : History n) (b : ℕ) (s : Bool) (hb : b < 24) :
    mass W (pending k t r S L b s) ≤ ∑ e ∈ candidates b s, ∑ i ∈ S,
      mass W (pending k t r (S.erase i) ((e,i)::L) (jump e) (keep b e)) := by
  unfold mass
  simp_rw [sum_comm (s:=S) (t:=univ)]
  rw [sum_comm (s:=candidates b s) (t:=univ)]
  apply sum_le_sum
  intro a _
  split
  · rename_i h
    obtain ⟨e,u,g,i,m,x,y⟩ := greedy h.2 hb
    have hx : pending k t r (S.erase i) ((e,i)::L) (jump e) (keep b e) a := by
      refine ⟨?_,y⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl|l
      · exact x
      exact h.1 z l
    apply le_trans _ (single_le_sum (fun _ _ => sum_nonneg
      (fun _ _ => ite_nonneg (nn a) le_rfl)) (mem_filter.mpr ⟨List.mem_toFinset.mpr u,g⟩))
    apply le_trans _ (single_le_sum (fun _ _ => ite_nonneg (nn a) le_rfl) m)
    rw [if_pos hx]
  exact sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => ite_nonneg (nn a) le_rfl))

/-- A band of probes suffices if a previously charged offer can only hit
outside the band. It needs no rate bound on markers outside the band. -/
structure Band (k : Fin 3) (t : ℕ) (r : Ticket) (W : Bucket n → ℚ) (lo hi : ℕ) where
  C : History n → ℚ
  base : ∀ {S L}, Available S L → mass W (realizes k t r L) ≤ C L
  row : ∀ {S L}, Available S L → ∀ e ∈ tokens, ∀ b, lo ≤ b → b < hi → Hits b e →
    (∑ i ∈ S, C ((e,i)::L)) ≤ 30/2048 * C L

theorem continueBand {lo hi : ℕ} (hhi : hi ≤ 24)
    (nn : ∀ a, 0 ≤ W a) (P : Band k t r W lo hi)
    (price : Bool → ℕ → ℕ)
    (finish : ∀ s b, hi ≤ b → price s b = scale)
    (priceStep : ∀ b s, b < hi →
      (∑ e ∈ candidates b s, (price (keep b e) (jump e):ℚ)) * (30/2048) ≤ price s b)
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

theorem continueBound (nn : ∀ a, 0 ≤ W a) (P : Budget k t r W)
    (b : ℕ) (s : Bool) {S : Finset (Fin n)} {L : History n} (ok : Available S L) :
    (scale:ℚ) * mass W (pending k t r S L b s) ≤ (fee s b:ℚ) * P.C L := by
  let Q : Band k t r W 0 24 := ⟨P.C,P.base,fun ok e u _ _ _ _ => P.row ok e u⟩
  exact continueBand le_rfl nn Q fee (fun s _ h => done s h) payStep b s ok (Nat.zero_le _)

theorem conditional (nn : ∀ a, 0 ≤ W a) (P : Budget k t r W) (ht : t < 44) (hn : n ≤ 28) :
    mass W (fun a => repair t k n a r) ≤ (678/1000000)*P.C [] := by
  have x := continueBound nn P 0 false .start
  have pos : 0 ≤ P.C [] := le_trans (sum_nonneg
    (fun a _ => ite_nonneg (nn a) le_rfl)) (P.base .start)
  have z : (fee false 0:ℚ) ≤ (scale:ℚ)*(678/1000000) := by decide +kernel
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

#print axioms conditional
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
