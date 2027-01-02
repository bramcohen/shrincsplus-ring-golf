import Uniform2754OutsideTripleRepairBound
import Uniform2754OutsideTripleTensorPoint
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
open Finset Contacts Batch Tensor Returns
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2700000
set_option maxRecDepth 16000
section
variable {n : ℕ} {k : Fin 3} {t : ℕ} {r : Ticket}
    {B : Type} [Fintype B] {tagger : Ticket → B}

def OneRate (k : Fin 3) (t : ℕ) (r : Ticket) (tagger : Ticket → B) (ρ : ℚ) :=
  ∀ e ∈ tokens, ∀ z, massAt (fun (_ : Unit) x => Masks.ind (At k t r e x)) tagger () z ≤
    ρ * massAt (fun (_ : Unit) _ => (1:ℚ)) tagger () z

private theorem avail {S : Finset (Fin n)} {L : History n} (ok : Available S L) :
    S.card + L.length = n ∧ ∀ i, i ∉ S → ∃ z ∈ L, z.2=i := by
  induction ok with
  | start => simp
  | @add S L i e _ hi _ ih =>
    constructor
    · have := card_pos.mpr ⟨i,hi⟩
      rw [card_erase_of_mem hi,List.length_cons]
      omega
    intro j hj
    by_cases eq : j=i
    · exact ⟨(e,i),List.mem_cons_self,eq.symm⟩
    obtain ⟨z,l,h⟩ := ih.2 j (fun h => hj (mem_erase.mpr ⟨eq,h⟩))
    exact ⟨z,List.mem_cons_of_mem _ l,h⟩

private theorem assigned {S : Finset (Fin n)} {L : History n} (ok : Available S L) :
    ∀ z ∈ L, z.1 ∈ tokens := by
  induction ok with
  | start => simp
  | add _ _ he ih =>
    intro z h
    rcases List.mem_cons.mp h with rfl|h
    · exact he
    exact ih _ h

def test (k : Fin 3) (t : ℕ) (r : Ticket) (L : History n) (i : Fin n) (x : Ticket) :=
  ∀ z ∈ L, z.2=i → At k t r z.1 x

private theorem factor {ρ : ℚ} (rates : OneRate k t r tagger ρ)
    {S : Finset (Fin n)} {L : History n} (ok : Available S L) (i : Fin n) (z : B) :
    massAt (fun (_ : Unit) x => Masks.ind (test k t r L i x)) tagger () z ≤
      (if i ∈ S then 1 else ρ) * massAt (fun (_ : Unit) _ => (1:ℚ)) tagger () z := by
  unfold massAt
  by_cases h : i ∈ S
  · rw [if_pos h,one_mul]
    apply avgMono
    intro x
    unfold Masks.ind
    split
    · dsimp only
      split <;> norm_num
    exact le_rfl
  rw [if_neg h]
  obtain ⟨e,l,eq⟩ := (avail ok).2 i h
  refine le_trans ?_ (rates e.1 (assigned ok _ l) z)
  apply avgMono
  intro x
  unfold Masks.ind
  split
  · dsimp only
    split
    · rename_i a
      rw [if_pos (a e l eq)]
    exact ite_nonneg zero_le_one le_rfl
  exact le_rfl

theorem history {ρ : ℚ} (rates : OneRate k t r tagger ρ) (F : (Fin n → B) → ℚ)
    (pos : ∀ z, 0 ≤ F z) {S : Finset (Fin n)} {L : History n} (ok : Available S L) :
    mass (fun a => F (tagger ∘ a)) (realizes k t r L) ≤
      ρ^L.length * ∑ a : Bucket n, F (tagger ∘ a) := by
  have d := Tensor.dominated (A := Ticket) (I := Fin n) (B := B) (test k t r L) tagger F pos (fun i => if i ∈ S then 1 else ρ)
    (fun i b => factor (tagger := tagger) rates ok i b)
  have prod : (∏ i : Fin n, if i ∈ S then (1:ℚ) else ρ) = ρ^L.length := by
    have h : ((univ : Finset (Fin n)) \ S).card = L.length := by
      rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
      have := (avail ok).1
      omega
    rw [←prod_sdiff (subset_univ S)]
    have a : ∏ i ∈ S, (if i ∈ S then (1:ℚ) else ρ) = 1 := prod_eq_one fun _ e => if_pos e
    rw [a,mul_one]
    exact (prod_congr rfl (fun i hi => if_neg (mem_sdiff.mp hi).2)).trans (by rw [prod_const,h])
  have eq (a : Bucket n) : (∀ i, test k t r L i (a i)) ↔ realizes k t r L a :=
    ⟨fun h z hz => h z.2 z hz rfl,fun h i z hz e => by rw [←e];exact h z hz⟩
  rw [prod] at d
  unfold avg at d
  rw [←mul_div_assoc,div_le_div_iff_of_pos_right
    (by exact Nat.cast_pos.mpr Fintype.card_pos : (0:ℚ) < Fintype.card (Bucket n))] at d
  refine le_trans (le_of_eq ?_) d
  apply sum_congr rfl
  intro a _
  simp [Masks.ind,eq]

theorem weighted {ρ : ℚ} (rates : OneRate k t r tagger ρ) (F : (Fin n → B) → ℚ)
    (pos : ∀ z, 0 ≤ F z) (hn : n ≤ 28) (ht : t<44)
    (nn : 0 ≤ ρ) (limit : n*ρ ≤ 30/2048) :
    mass (fun a => F (tagger ∘ a)) (fun a => repair t k n a r) ≤
      (678/1000000) * ∑ a : Bucket n, F (tagger ∘ a) := by
  let C (L : History n) := ρ^L.length * ∑ a : Bucket n, F (tagger ∘ a)
  have row {S : Finset (Fin n)} {L : History n} (ok : Available S L) (e : Token) :
      (∑ i ∈ S, C ((e,i)::L)) ≤ 30/2048 * C L := by
    have cs : (S.card:ℚ)*ρ ≤ 30/2048 := by
      have a := (avail ok).1
      exact le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (show S.card≤n by omega)) nn) limit
    have p : 0 ≤ C L := mul_nonneg (pow_nonneg nn _) (sum_nonneg (fun _ _ => pos _))
    apply le_trans _ (mul_le_mul_of_nonneg_right cs p)
    unfold C
    simp only [List.length_cons,sum_const,nsmul_eq_mul,pow_succ]
    exact le_of_eq (by ring)
  let P : Budget k t r (fun a : Bucket n => F (tagger ∘ a)) :=
    ⟨C,fun ok => history rates F pos ok,fun ok e _ => row ok e⟩
  simpa only [P,C,List.length_nil,pow_zero,one_mul] using
    conditional (fun _ => pos _) P ht hn

#print axioms weighted
end

theorem flat : ∀ k : Fin 3, ∀ t : Fin 45, 7 ≤ k.val+t.val →
    marginal k t.val ≤ (1:ℚ)/2048 := by decide +kernel

private theorem evalTag (k : Fin 3) (f : Unit → Ticket → ℚ) (z : Terminal) :
    massAt f (tag k) () z = avg (fun x => if tag k x=z then f () x else 0) := by
  unfold massAt
  congr 1
  funext x
  by_cases h : tag k x=z <;> simp only [h,if_true,if_false]

theorem terminal (k : Fin 3) {t : ℕ} (ht : t ≤ 19) (r : Ticket) :
    OneRate k t r (tag k) (1/2048*(2050/2048)) := by
  intro e h z
  rw [evalTag,evalTag]
  have lo := ((mem_tokens _).mp h).1
  have hi : t+1+e.1 ≤ 29 := by omega
  let Q (x : Site) := t+1+e.1 ≤ 45 ∧ 6 ≤ k.val+t+e.1 ∧
    (firstFrame k r t).atSite e.1 x (1024+e.2)
  have pos : 0 ≤ avg (fun x => if tag k x = z then (1:ℚ) else 0) := by
    unfold avg
    exact div_nonneg (sum_nonneg fun _ _ => ite_nonneg zero_le_one le_rfl) (Nat.cast_nonneg _)
  by_cases age : 6 ≤ k.val+t+e.1
  · have eq (x : Ticket) : At k t r e x = Q ((Event.path k x).site (t+1+e.1)) := rfl
    simp only [eq]
    refine le_trans (sparsePoint k hi Q (fun _ _ a b => FrameOf.siteUnique a.2.2 b.2.2) z) ?_
    apply mul_le_mul_of_nonneg_right _ pos
    exact mul_le_mul_of_nonneg_right
      (flat k ⟨t+1+e.1,by omega⟩ (by dsimp;omega)) (by norm_num)
  have no (x : Ticket) : ¬ At k t r e x := fun a => age a.2.1
  simp only [Masks.ind,no,if_false,ite_self,avgConst]
  exact mul_nonneg (by norm_num) pos

variable {n : ℕ}

theorem withTerminal (k : Fin 3) (r : Ticket) {t : ℕ} (ht : t ≤ 19) (hn : n ≤ 28)
    (F : (Fin n → Terminal) → ℚ) (pos : ∀ z, 0 ≤ F z) :
    mass (fun a => F (tag k ∘ a)) (fun a => repair t k n a r) ≤
      (678/1000000) * ∑ a : Bucket n, F (tag k ∘ a) := by
  apply weighted (terminal k ht r) F pos hn (by omega) (by norm_num)
  have e : (n:ℚ) ≤ 28 := by exact_mod_cast hn
  linarith

#print axioms withTerminal
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
