import Alias29WaveDemand
namespace Short2755.Primary.RootGame.Alias29.Contacts.Wave
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000
set_option maxRecDepth 8500

def work (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => 2*work m i + min m (2^(i+1))
variable {H : Type} [Fintype H] (p : Tapes H)
theorem lower (t : ℕ) (A : Finset Site) (s : A ⊆ known p t)
    (h : ℕ) (l : h ≤ 11) (u : t+h ≤ 46) :
    A.card * 2^h ≤ (demand A h (known p (t+h))).card + Fintype.card H * work A.card h := by
  induction h with
  | zero =>
    simp only [pow_zero,mul_one,work,mul_zero,add_zero]
    apply card_le_card_of_injOn (fun x => (x,0))
    · intro x hx
      refine mem_filter.mpr ⟨mem_product.mpr ⟨hx,mem_range.mpr (by simp)⟩,?_⟩
      have e : seek 0 (x,0) = x := by apply Fin.ext;simp [seek,Nat.mod_eq_of_lt x.isLt]
      rw [e];exact s hx
    exact fun _ _ _ _ e => congrArg Prod.fst e
  | succ i ih =>
    have old := ih (by omega) (by omega)
    have cur := source p t A i l u
    rw [pow_succ,←Nat.mul_assoc,work,Nat.mul_add,Nat.mul_left_comm (Fintype.card H) 2]
    omega

theorem restrict (t : ℕ) (A : Finset Site) (s : A ⊆ known p t)
    (h : ℕ) (l : h ≤ 11) (u : t+h ≤ 46) :
    A.card * 2^h ≤ (known p (t+h)).card * min A.card (2^h) + Fintype.card H * work A.card h :=
  (lower p t A s h l u).trans (add_le_add (demandBound _ _ _ l) le_rfl)

theorem shrink {q t h y : ℕ} (hq : Fintype.card H ≤ q)
    (l : h ≤ 11) (u : t+h ≤ 46) (old : (known p (t+h)).card ≤ y)
    (m : ℕ) (check : y * min (m+1) (2^h) + q * work (m+1) h < (m+1)*2^h) :
    (known p t).card ≤ m := by
  by_contra! jm
  obtain ⟨A,s,c⟩ := exists_subset_card_eq (show m+1 ≤ _ from jm)
  have e := restrict p t A s h l u
  rw [c] at e
  exact check.not_ge (e.trans (add_le_add (Nat.mul_le_mul_right _ old) (Nat.mul_le_mul_right _ hq)))
theorem finalSize : (known p 46).card ≤ Fintype.card H := by
  refine le_trans (b:=(univ.image (fun j => p.pos j 46)).card) (card_le_card ?_)
    (card_image_le.trans card_univ.le)
  intro x h
  have e : Visited p 46 x := (mem_filter.mp h).2
  obtain ⟨j,m⟩ := e
  exact mem_image.mpr ⟨j,mem_univ j,m⟩
#print axioms shrink
end
end Short2755.Primary.RootGame.Alias29.Contacts.Wave
