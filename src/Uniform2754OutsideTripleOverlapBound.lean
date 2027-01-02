import Uniform2754OutsideStoredOverlapUnits
import Uniform2754OutsideTripleOverlapChain
import Uniform2754OutsideTripleExceptionGroup
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Units
noncomputable section
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option maxHeartbeats 120000000
set_option maxRecDepth 26000


theorem ok3 : ∀ b : Fin 29, ∀ i : Fin 8, ∀ m : Fin 21, test (33+b.val) i m := by decide +kernel
end
noncomputable section
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option maxHeartbeats 120000000
set_option maxRecDepth 26000


theorem ok2 : ∀ b : Fin 21, ∀ i : Fin 8, ∀ m : Fin 21, test (12+b.val) i m := by decide +kernel
end
noncomputable section
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option maxHeartbeats 120000000
set_option maxRecDepth 26000


theorem ok1 : ∀ b : Fin 6, ∀ i : Fin 8, ∀ m : Fin 21, test (6+b.val) i m := by decide +kernel
end
noncomputable section
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option maxHeartbeats 120000000
set_option maxRecDepth 26000


theorem ok0 : ∀ b : Fin 6, ∀ i : Fin 8, ∀ m : Fin 21, test (0+b.val) i m := by decide +kernel
end
noncomputable section
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option maxHeartbeats 120000000
set_option maxRecDepth 26000

theorem table (b i m : ℕ) (hb : b < 62) (hi : i < 8) (hm : m < 21) : test b i m := by
  by_cases e0 : b < 6
  · have eq := ok0 ⟨b-0,by omega⟩ ⟨i,hi⟩ ⟨m,hm⟩
    change test (0+(b-0)) i m at eq
    rwa [show 0+(b-0)=b by omega] at eq
  by_cases e1 : b < 12
  · have eq := ok1 ⟨b-6,by omega⟩ ⟨i,hi⟩ ⟨m,hm⟩
    change test (6+(b-6)) i m at eq
    rwa [show 6+(b-6)=b by omega] at eq
  by_cases e2 : b < 33
  · have eq := ok2 ⟨b-12,by omega⟩ ⟨i,hi⟩ ⟨m,hm⟩
    change test (12+(b-12)) i m at eq
    rwa [show 12+(b-12)=b by omega] at eq
  by_cases e3 : b < 62
  · have eq := ok3 ⟨b-33,by omega⟩ ⟨i,hi⟩ ⟨m,hm⟩
    change test (33+(b-33)) i m at eq
    rwa [show 33+(b-33)=b by omega] at eq
  omega
end
noncomputable section
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option maxHeartbeats 5800000
set_option maxRecDepth 26000

theorem transition {m b p : ℕ} (hp : p ≤ b) (go : fee m b p ≠ scale) :
    ∃ j ≤ p, (∑ e ∈ wholeCandidates b j,(fee m (wholeJump e) (b+1):ℚ)) * (26/2047) ≤ fee m b p ∧
      ∀ c, units c ≤ m → fee (m-units c) (b+3*units c) j ≤ fee m b p := by
  have small : b+3*m < 62 := by by_contra h;exact go (if_neg h)
  have hb : b < 62 := by omega
  have look : ix b p < nReps b ∧ ix b p < 8 ∧ rep b (ix b p) ≤ p :=
    lookup ⟨b,hb⟩ ⟨p,by omega⟩ hp
  rw [fee,if_pos small] at go ⊢
  have z := (((table b _ m hb look.2.1 (by omega)).resolve_left
    (Nat.not_le.mpr look.1)).resolve_left (Nat.not_le.mpr small)).resolve_left go
  refine ⟨_,look.2.2,?_,?_⟩
  · have h := (Nat.mul_le_mul_left 26 (sumList (wholeRelevant b) (due m b (rep b (ix b p))))).trans z.1
    unfold due wholeEligible at h
    rw [←sum_filter] at h
    rw [←mul_div_assoc,div_le_iff₀ (by norm_num : (0:ℚ)<2047),mul_comm _ 26,mul_comm _ 2047]
    unfold wholeCandidates
    unfold wholeRelevant at h
    exact_mod_cast h
  intro c
  obtain ⟨_,a,b,d,e,f⟩ := z
  unfold units
  split_ifs <;> assumption

variable {n : ℕ} {k : Fin 3} {t : ℕ} {r : Ticket} {W : Bucket n → ℚ}
    {v : Bucket n} {F : Finset (Fin n)}

def free (k : Fin 3) (t : ℕ) (r : Ticket) (W : Bucket n → ℚ) (F : Finset (Fin n)) :=
  ∀ i, i ∉ F → ∀ e ∈ tokens, Local k t r W i e (1/2047)

theorem run (reserve : ℕ) (nn : ∀ a,0 ≤ W a) (R : free k t r W F) (hn : (univ \ F).card ≤ 26)
    (b p : ℕ) {S : Finset (Fin n)} {L : History n} (ok : Available S L) (hp : p ≤ b)
    (B : Finset (Fin n)) (sub : B ⊆ F) :
    (scale:ℚ) * mass W (omitPending reserve v F B k t r S L b p) ≤
    (fee (reserve+load k t r v B) b p:ℚ) * mass W (realizes k t r L) := by
  suffices ∀ m, 62 ≤ b+m → (scale:ℚ) * mass W (omitPending reserve v F B k t r S L b p) ≤
      (fee (reserve+load k t r v B) b p:ℚ) * mass W (realizes k t r L) from this 62 (by omega)
  have close (b p : ℕ) (S : Finset (Fin n)) (L : History n) (B : Finset (Fin n))
      (done : fee (reserve+load k t r v B) b p = scale) :
      (scale:ℚ) * mass W (omitPending reserve v F B k t r S L b p) ≤
      (fee (reserve+load k t r v B) b p:ℚ) * mass W (realizes k t r L) := by
    rw [done]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    unfold mass
    apply sum_le_sum
    intro a _
    split
    · rename_i e; rw [if_pos e.1]
    exact ite_nonneg (nn a) le_rfl
  intro m
  induction m generalizing b p S L B with
  | zero =>
    intro h
    exact close b p S L B (if_neg (by omega))
  | succ m ih =>
    intro h
    by_cases done : fee (reserve+load k t r v B) b p = scale
    · exact close b p S L B done
    have hb : b < 62 := by by_contra e; exact done (if_neg (by omega))
    obtain ⟨j,jp,pay,skip⟩ := transition hp done
    have pos : 0 ≤ mass W (realizes k t r L) := sum_nonneg
      (fun a _ => ite_nonneg (nn a) le_rfl)
    have reduced : mass W (omitPending reserve v F B k t r S L b p) ≤
        mass W (omitPending reserve v F B k t r S L b j) := by
      unfold mass
      apply sum_le_sum
      intro a _
      split
      · rename_i prev
        rw [if_pos (show omitPending reserve v F B k t r S L b j a from ?_)]
        refine ⟨prev.1,?_⟩
        intro z hz sz good
        obtain ⟨e,he,hit,g,other⟩ := prev.2 z hz sz good
        exact ⟨e,he,hit,weak jp (hp.trans hz) hit g,other⟩
      exact ite_nonneg (nn a) le_rfl
    refine le_trans (mul_le_mul_of_nonneg_left reduced (Nat.cast_nonneg _)) ?_
    by_cases clean : Clear k t r v B b
    · apply le_trans (mul_le_mul_of_nonneg_left (omitExpand (reserve:=reserve) nn S L b j (by by_contra! h;exact done (if_neg (by omega))) clean) (Nat.cast_nonneg _))
      apply le_trans _ (mul_le_mul_of_nonneg_right pay pos)
      rw [mul_sum,mul_assoc,sum_mul]
      apply sum_le_sum
      intro e he
      obtain ⟨u,⟨_,gt⟩,_⟩ := wholeMem.mp he
      have row : (∑ i ∈ S \ F, mass W (realizes k t r ((e,i)::L))) ≤
          26/2047 * mass W (realizes k t r L) := by
        refine le_trans (sum_le_sum (fun i hi => localized ok (mem_sdiff.mp hi).1
          (R i (mem_sdiff.mp hi).2 e u))) ?_
        rw [sum_const,nsmul_eq_mul,←mul_assoc]
        have inc : S \ F ⊆ univ \ F := fun i hi =>
          mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hi).2⟩
        have le : ((S \ F).card:ℚ) ≤ 26 := by exact_mod_cast (card_le_card inc).trans hn
        exact mul_le_mul_of_nonneg_right (by linarith only [le]) pos
      apply le_trans _ (mul_le_mul_of_nonneg_left row (Nat.cast_nonneg _))
      rw [mul_sum,mul_sum]
      apply sum_le_sum
      intro i hi
      exact ih (wholeJump e) (b+1) (.add ok (mem_sdiff.mp hi).1 u) (by omega)
        B sub (by omega)
    unfold Clear at clean
    push Not at clean
    obtain ⟨i,mi,hit⟩ := clean
    let c := depth k t r (v i)
    have card : units c + load k t r v (B.erase i) = load k t r v B :=
      add_sum_erase B (fun j => units (depth k t r (v j))) mi
    have price := skip c (by omega)
    rw [show reserve+load k t r v B - units c = reserve+load k t r v (B.erase i) by omega] at price
    have positive : 1 ≤ units c := by unfold units;split_ifs <;> decide
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr price) pos)
    refine le_trans ?_ (ih (b+3*units c) j ok (by omega) (B.erase i)
      ((erase_subset _ _).trans sub) (by omega))
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    unfold mass
    apply sum_le_sum
    intro a _
    split
    · rename_i prev
      have q : omitPending reserve v F (B.erase i) k t r S L (b+3*units c) j a := by
        refine ⟨prev.1,?_⟩
        intro z hz sz good
        apply prev.2 z (by omega) sz
        intro d hd
        by_cases eq : d=i
        · subst d; exact width hb (by omega) hz hit
        exact good d (mem_erase.mpr ⟨eq,hd⟩)
      rw [if_pos q]
    exact ite_nonneg (nn a) le_rfl
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Units
