import ReaderFiniteCore2752

/-! Single-answer replacement at a minimum. See ReaderSevenExchange2752.md. -/
namespace Uniform2752.Reader.ConcreteKernel.InstalledPosterior.FiniteCore
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {I K W : Type} [Fintype W]
    (A : Finset I) (edge : I → K → W → Prop) (cap : K → ℚ) (m : I → ℚ)
    (U : K → W → Prop)

def loss : ℚ := ∑ i ∈ A, if hit edge U i then 0 else m i

def saved : ℚ := ∑ i ∈ A, if hit edge U i then m i else 0

def gain (k : K) (w : W) : ℚ :=
  ∑ i ∈ A, if ¬ hit edge U i ∧ edge i k w then m i else 0

def withoutWord (k : K) (v : W) (l : K) (x : W) : Prop :=
  U l x ∧ (l = k → x ≠ v)

def withWord (k : K) (w : W) (l : K) (x : W) : Prop :=
  U l x ∨ l = k ∧ x = w

def damage (k : K) (v : W) : ℚ :=
  ∑ i ∈ A, if hit edge U i ∧ ¬ hit edge (withoutWord U k v) i then m i else 0

theorem add_word_fits (ok : fits cap U) (k : K) (w : W)
    (room : (((univ.filter (U k)).card + 1 : ℕ) : ℚ) ≤ cap k) :
    fits cap (withWord U k w) := by
  intro l
  by_cases eq : l = k
  · subst l
    have sub : univ.filter (withWord U k w k) ⊆ insert w (univ.filter (U k)) := by
      intro x hx
      rcases (mem_filter.mp hx).2 with kept | added
      · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,kept⟩)
      · exact mem_insert.mpr (.inl added.2)
    exact le_trans (Nat.cast_le.mpr ((card_le_card sub).trans (card_insert_le _ _))) room
  · have same : withWord U k w l = U l := by
      funext x
      simp [withWord,eq]
    rw [same]
    exact ok l

theorem replace_word_fits (ok : fits cap U) (k : K) (v w : W) (old : U k v) :
    fits cap (withWord (withoutWord U k v) k w) := by
  have smaller : fits cap (withoutWord U k v) := by
    intro l
    apply le_trans _ (ok l)
    apply Nat.cast_le.mpr
    apply card_le_card
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2.1⟩
  apply add_word_fits cap _ smaller
  have eq : univ.filter (withoutWord U k v k) = (univ.filter (U k)).erase v := by
    ext x
    simp [withoutWord, and_comm]
  rw [eq,card_erase_add_one (mem_filter.mpr ⟨mem_univ _,old⟩)]
  exact ok k

theorem gain_le_damage (nn : ∀ i ∈ A, 0 ≤ m i) (ok : fits cap U)
    (best : ∀ V, fits cap V → loss A edge m U ≤ loss A edge m V)
    (k : K) (w v : W) (old : U k v) :
    gain A edge m U k w ≤ damage A edge m U k v := by
  let T := withoutWord U k v
  let V := withWord T k w
  have opt : loss A edge m U ≤ loss A edge m V :=
    best V (replace_word_fits cap U ok k v w old)
  suffices h : loss A edge m V + gain A edge m U k w ≤ loss A edge m U + damage A edge m U k v by
    exact le_of_add_le_add_left (le_trans (add_le_add opt le_rfl) h)
  unfold loss gain damage
  rw [← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum ?_
  intro i hi
  have pos := nn i hi
  have keep : hit edge T i → hit edge V i := by
    rintro ⟨l,x,e,h⟩
    exact ⟨l,x,e,.inl h⟩
  have add : edge i k w → hit edge V i := fun e => ⟨k,w,e,.inr ⟨rfl,rfl⟩⟩
  by_cases h : hit edge U i
  · by_cases t : hit edge T i
    · simp [h,keep t,show hit edge (withoutWord U k v) i from t]
    · have gone : ¬ hit edge (withoutWord U k v) i := t
      by_cases b : hit edge V i <;> simp [h,b,gone,pos]
  · by_cases e : edge i k w
    · simp [h,e,add e]
    · by_cases b : hit edge V i <;> simp [h,e,b,pos]

theorem total_damage_le_saved (nn : ∀ i ∈ A, 0 ≤ m i) (k : K) :
    ∑ v ∈ univ.filter (U k), damage A edge m U k v ≤ saved A edge m U := by
  unfold damage saved
  rw [sum_comm]
  refine sum_le_sum ?_
  intro i hi
  have pos := nn i hi
  by_cases h : hit edge U i
  · rw [if_pos h]
    obtain ⟨l,x,e,selected⟩ := h
    apply le_trans (b := ∑ v ∈ univ.filter (U k), if x = v then m i else 0)
    · apply sum_le_sum
      intro v _
      by_cases eq : x = v
      · rw [if_pos eq]
        split
        · exact le_rfl
        · exact pos
      · have kept : hit edge (withoutWord U k v) i := ⟨l,x,e,selected,fun _ => eq⟩
        simp [kept,eq]
    · rw [sum_ite_eq _ x (fun _ => m i)]
      split
      · exact le_rfl
      · exact pos
  · simp [h]

theorem gain_nonpos_of_room (nn : ∀ i ∈ A, 0 ≤ m i) (ok : fits cap U)
    (best : ∀ V, fits cap V → loss A edge m U ≤ loss A edge m V)
    (k : K) (w : W) (room : (((univ.filter (U k)).card + 1 : ℕ) : ℚ) ≤ cap k) :
    gain A edge m U k w ≤ 0 := by
  let V := withWord U k w
  have opt := best V (add_word_fits cap U ok k w room)
  suffices h : loss A edge m V + gain A edge m U k w ≤ loss A edge m U by
    exact le_of_add_le_add_left ((add_le_add opt le_rfl).trans (h.trans_eq (add_zero _).symm))
  unfold loss gain
  rw [← sum_add_distrib]
  refine sum_le_sum ?_
  intro i hi
  have pos := nn i hi
  by_cases h : hit edge U i
  · have kept : hit edge V i := by
      obtain ⟨l,x,e,s⟩ := h
      exact ⟨l,x,e,.inl s⟩
    simp [h,kept]
  · by_cases e : edge i k w
    · have newHit : hit edge V i := ⟨k,w,e,.inr ⟨rfl,rfl⟩⟩
      simp [h,e,newHit]
    · by_cases b : hit edge V i <;> simp [h,e,b,pos]

theorem capacity_mul_gain_le_saved (nn : ∀ i ∈ A, 0 ≤ m i) (ok : fits cap U)
    (best : ∀ V, fits cap V → loss A edge m U ≤ loss A edge m V)
    (k : K) (w : W) (n : ℕ) (eq : cap k = (n : ℚ)) :
    (n : ℚ) * gain A edge m U k w ≤ saved A edge m U := by
  have count : (univ.filter (U k)).card ≤ n := Nat.cast_le.mp ((ok k).trans_eq eq)
  rcases count.eq_or_lt with full | spare
  · rw [← full,← nsmul_eq_mul,← sum_const]
    exact le_trans (sum_le_sum fun v hv =>
      gain_le_damage A edge cap m U nn ok best k w v (mem_filter.mp hv).2)
      (total_damage_le_saved A edge m U nn k)
  · have room : (((univ.filter (U k)).card + 1 : ℕ) : ℚ) ≤ cap k := by
      rw [eq]
      exact Nat.cast_le.mpr spare
    apply le_trans (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n)
      (gain_nonpos_of_room A edge cap m U nn ok best k w room))
    unfold saved
    apply sum_nonneg
    intro i hi
    split
    · exact nn i hi
    · exact le_rfl

#print axioms gain_le_damage
#print axioms total_damage_le_saved
#print axioms capacity_mul_gain_le_saved
end
end Uniform2752.Reader.ConcreteKernel.InstalledPosterior.FiniteCore
