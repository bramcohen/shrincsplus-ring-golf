import Alias29ContactsGuardOnly
import Alias29ContactsScale
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 15000

/-- The unconditional chance of a signature collision requires no uniformity
assumption on the induced signature distribution. -/
theorem collision {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] (sig : X → Y) :
    1 ≤ (Fintype.card Y : ℚ) *
      avg (fun a => avg (fun b => Masks.ind (sig b = sig a))) := by
  letI : DecidableEq Y := Classical.typeDecidableEq Y
  let p (y : Y) := avg fun b => Masks.ind (sig b = y)
  have sums : ∑ y, p y = 1 := by
    unfold p
    rw [←avgSeries]
    have one (a : X) : ∑ y, Masks.ind (sig a = y) = 1 := by
      rw [sum_eq_single (sig a)]
      · exact if_pos rfl
      · intro y _ hy; exact if_neg (Ne.symm hy)
      · exact fun h => False.elim (h (mem_univ _))
    simp_rw [one, avgConst]
  have eq : avg (fun a => avg (fun b => Masks.ind (sig b = sig a))) = ∑ y, p y ^ 2 := by
    change avg (fun a => p (sig a)) = _
    have e : (fun a => p (sig a)) = (fun a => ∑ y, p y * Masks.ind (sig a = y)) := by
      funext a
      rw [sum_eq_single (sig a)]
      · rw [show Masks.ind (sig a = sig a) = 1 from if_pos rfl,mul_one]
      · intro y _ hy; rw [show Masks.ind (sig a = y) = 0 from if_neg (Ne.symm hy),mul_zero]
      · exact fun h => False.elim (h (mem_univ _))
    rw [e,avgSeries]
    exact sum_congr rfl fun y _ => (avgTimes _ _).trans (sq (p y)).symm
  have c : (∑ y, p y)^2 ≤ (↑(univ : Finset Y).card : ℚ) * ∑ y, p y ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  rw [eq]
  rwa [sums,one_pow,card_univ] at c

private theorem avgHead {X : Type} [Fintype X] [Nonempty X] (q : ℕ) (g : X → ℚ) :
    avg (fun a : Fin (q+1) → X => g (a 0)) = avg g := by
  rw [avgCongr (Fin.consEquiv (fun _ : Fin (q+1) => X)).symm,avgProd]
  apply congrArg avg
  funext a
  simp only [Equiv.symm_symm,Fin.consEquiv_apply,Fin.cons_zero,avgConst]

theorem screenFloor {Y : Type} [Fintype Y] (sig : Ticket → Y) (A : Occurrence)
    (k : Fin 3) (q : ℕ)
    (includes : ∀ (a : Bucket (q+1)) (r : Ticket), sig r = sig (a 0) → A k (q+1) a r) :
    Load.unitCap k ≤ (Fintype.card Y : ℚ) * occurrenceCost A k (q+1) := by
  let g (t : Ticket) := avg fun r => Masks.ind (sig r = sig t)
  have h : Load.unitCap k * avg g ≤ occurrenceCost A k (q+1) := by
    rw [←avgHead q g,←avgTimes,occurrenceCost]
    apply avgMono
    intro a
    apply mul_le_mul_of_nonneg_left _ (Load.capPos k)
    apply avgMono
    intro r
    unfold Masks.ind
    split
    · rename_i e
      rw [if_pos (includes a r e)]
    exact ite_nonneg zero_le_one le_rfl
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))
  rw [mul_left_comm]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (collision sig) (Load.capPos k)

abbrev Suffix := Site × (Fin 26 → Bool) × (Fin 6 → Fin 2025) × Fin 255

def signature (k : Fin 3) (r : Ticket) : Suffix :=
  let v := splitRanks r.2
  ((Event.path k r).site 20,fun j => Event.turn r (20+j.val),
   fun b => ⟨(v.1 ⟨5+b.val,by omega⟩).val, by
     have e := (v.1 ⟨5+b.val,by omega⟩).isLt
     exact e.trans_le (by unfold radix; split_ifs <;> decide)⟩, v.2)

def screen : Occurrence := fun k _ a r =>
  (∀ j, 20 ≤ j → j < 44 → Event.valid k a r j) ∧
    Guard (Event.terminal k ∘ a) (Event.terminal k r)

theorem coversSuffix {k : Fin 3} {q : ℕ} (a : Bucket (q+1)) (r : Ticket)
    (e : signature k r = signature k (a 0)) : screen k (q+1) a r := by
  have st : (Event.path k r).site 20 = (Event.path k (a 0)).site 20 := congrArg Prod.fst e
  have turns (j : ℕ) (lo : 20 ≤ j) (hi : j < 46) :
      Event.turn r j = Event.turn (a 0) j := by
    have u : Event.turn r (20+(j-20)) = Event.turn (a 0) (20+(j-20)) :=
      congrFun (congrArg (fun s : Suffix => s.2.1) e) ⟨j-20,by omega⟩
    rwa [Nat.add_sub_of_le lo] at u
  have moves (j : ℕ) (lo : 20 ≤ j) (hi : j ≤ 44) :
      (Event.path k r).site j = (Event.path k (a 0)).site j := by
    induction j, lo using Nat.le_induction with
    | base => exact st
    | succ j hj ih =>
      rw [(Event.path k r).follows,(Event.path k (a 0)).follows,ih (by omega)]
      exact congrArg _ (turns j hj (by omega))
  constructor
  · intro j lo hi
    have eq : Event.digits r j = Event.digits (a 0) j := by
      let b : Fin 11 := ⟨j/4,by omega⟩
      have d : (splitRanks r.2).1 b = (splitRanks (a 0).2).1 b := by
        apply Fin.ext
        have v := congrArg Fin.val (congrFun (congrArg (fun s : Suffix => s.2.2.1) e)
          ⟨j/4-5,by omega⟩)
        have he : b = (⟨5+(j/4-5),by omega⟩ : Fin 11) := by
          apply Fin.ext
          change j/4 = 5+(j/4-5)
          omega
        rw [he]
        exact v
      unfold Event.digits
      rw [ordinaryAt _ j b rfl,ordinaryAt _ j b rfl,d]
    refine Or.inr ⟨0,?_,eq.le⟩
    change step ((Event.path k (a 0)).site j) (!(Event.turn (a 0) j)) =
      step ((Event.path k r).site j) (!(Event.turn r j))
    rw [moves j lo hi.le,turns j lo (by omega)]
  · have ge : Event.terminal k r = Event.terminal k (a 0) := by
      have g : (splitRanks r.2).2 = (splitRanks (a 0).2).2 := congrArg (fun s : Suffix => s.2.2.2) e
      change End.mk ((Event.path k r).site 44) (Event.turn r 44) (Event.turn r 45) (Event.last r) =
        End.mk ((Event.path k (a 0)).site 44) (Event.turn (a 0) 44) (Event.turn (a 0) 45) (Event.last (a 0))
      rw [moves 44 (by decide) le_rfl,turns 44 (by decide) (by decide),turns 45 (by decide) (by decide)]
      unfold Event.last
      rw [g]
    rw [ge]
    exact ⟨⟨0,Or.inr ⟨rfl,le_rfl⟩⟩,⟨0,Or.inl ⟨rfl,le_rfl⟩⟩,Or.inl ⟨0,Or.inr ⟨rfl,le_rfl⟩⟩⟩

theorem signatureCost (k : Fin 3) (q : ℕ) :
    Load.unitCap k ≤ (2049 * 2^26 * 2025^6 * 255 : ℚ) * occurrenceCost screen k (q+1) := by
  have h := screenFloor (signature k) screen k q coversSuffix
  rw [show (Fintype.card Suffix : ℚ) = 2049 * 2^26 * 2025^6 * 255 by
    simp only [Suffix,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Site]
    norm_num] at h
  exact h

theorem screenTooLarge :
    50000 / 10^6 ≤ Load.commonPrice 0 9 * occurrenceCost screen 0 10 := by
  have h : (50000 / 10^6 : ℚ) * (2049*2^26*2025^6*255) ≤
      Load.commonPrice 0 9 * Load.unitCap 0 := by decide +kernel
  have p : 0 ≤ Load.commonPrice 0 9 := by unfold Load.commonPrice Load.common; positivity
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℚ) < 2049*2^26*2025^6*255)
  exact h.trans ((mul_le_mul_of_nonneg_left (signatureCost 0 9) p).trans_eq (by ring))

#print axioms screenTooLarge
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple

-- rss41003
