import Uniform2754ChainBinsMask
import Uniform2754ChainHistoryTerminal
import Alias29ContactsGuardEnd
namespace Short2755.Primary.RootGame.Alias29.Reentry.ChainBins
open Finset Contacts PhysicalRanks Paths Paired.ChainHistory
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 15000

theorem centerLive (s : Paired.Status) : s.live = true ↔ kind 11 s = .center := by
  cases s <;> simp only [kind,ageKind,Paired.Status.live] <;> (try split_ifs) <;> simp

variable {X H : Type} [Fintype H] [DecidableEq H] {u : ℕ} {p : X → Path}
  {key : X → Fin u} {v : Word44} {S : H → Finset X} {M : H → ℚ} {g : H → Paired.Status}
abbrev count (g : H → Paired.Status) := (cohort g .center).card

theorem closed (old : ∀ j, Paired.History p key (fromRoute v) (S j) 11 (M j) (g j))
    (a : H → X) (h : ∀ j, a j ∈ S j) (x : ℚ) (hx : 0 ≤ x) (i : ℕ) :
    let y := (fromRoute v).site 44
    let m := momentAt y (sitesOf p a) 1
    let d := momentAt y (sitesOf p a) 2 * ratio (Fintype.card H) (count g) * Lanes.factor i
    value p v (terms p v x hx) a 11 i =
    if i=0 ∨ count g=0 then m*x else quote m d x := by
  have hit (j : H) : (p (a j)).site 44 = (fromRoute v).site 44 ↔ kind 11 (g j) = .center :=
    ((old j).1 (a j) (h j)).trans (centerLive _)
  have size : finalCount (paths (p ∘ a)) v = count g := by
    rw [finalEq,Tapes.count,count,Paired.ChainHistory.cohort,card_eq_sum_ones,sum_filter]
    apply sum_congr rfl
    intro j _
    change (if (p (a j)).site 44 = (fromRoute v).site 44 then 1 else 0) = _
    rw [if_congr (hit j) rfl rfl]
  have l : fullFrom (p ∘ a) (fromRoute v) 11 ↔ count g≠0 := by
    rw [count,←Nat.pos_iff_ne_zero,card_pos]
    constructor
    · intro t
      obtain ⟨j,hj⟩ := t _ le_rfl le_rfl
      exact ⟨j,mem_filter.mpr ⟨mem_univ _,(hit j).mp hj⟩⟩
    rintro ⟨j,hj⟩ k d e
    rw [show k = 4*11 from le_antisymm e d]
    exact ⟨j,(hit j).mpr (mem_filter.mp hj).2⟩
  let : Nonempty (Strip H) := ⟨fun j _ => ⟨0,(Paths.limits _).1⟩⟩
  unfold value balance score sitesOf
  simp only [future,show 11-11=0 by decide,List.range'_zero,List.map_nil,
    l,avgConst,Lanes.pay,Lanes.mass,Lanes.cost,List.prod_nil,List.sum_nil,mul_one,pow_zero]
  simp only [terms,Paths.coeff,guardData,Function.comp_apply,size,ratio]
  by_cases e : count g=0
  · simp [e]
  simp only [e,ne_eq,not_false_eq_true,if_true,or_false]
  split
  · rfl
  congr 2
  ring

def endCost (fee : Bool → ℚ) (q k : ℕ) (x : ℚ) (i : ℕ) :=
  if i=0 ∨ k=0 then fee false*x else quote (fee false) (fee true*ratio q k*Lanes.factor i) x

theorem endBound [DecidableEq X] (old : ∀ j, Paired.History p key (fromRoute v) (S j) 11 (M j) (g j))
    (fee : Bool → ℚ) (pos : ∀ s, 0 ≤ fee s)
    (cap : ∀ sq : Bool, (∑ a ∈ Fintype.piFinset S,
      momentAt ((fromRoute v).site 44) (sitesOf p a) (if sq then 2 else 1)) ≤
      (∏ j, M j)*fee sq)
    (x : ℚ) (hx : 0 ≤ x) (i : ℕ) :
    ∑ a ∈ Fintype.piFinset S, value p v (terms p v x hx) a 11 i ≤
      (∏ j, M j)*endCost fee (Fintype.card H) (count g) x i := by
  refine le_trans (le_of_eq (sum_congr rfl (fun a ha =>
    closed old a (Fintype.mem_piFinset.mp ha) x hx i))) ?_
  have m := cap false
  have d := cap true
  have f : 0 ≤ Lanes.factor i := by unfold Lanes.factor;positivity
  by_cases h : i=0 ∨ count g=0
  · simp only [endCost,h,if_true,←sum_mul,←mul_assoc]
    exact mul_le_mul_of_nonneg_right m hx
  simp only [endCost,if_neg h]
  refine supportSum _ _ _ (fun a => momentPositive ..)
    (fun a => mul_nonneg (mul_nonneg (momentPositive ..) (ratioPos ..)) f)
    hx (pos _) (mul_nonneg (mul_nonneg (pos _) (ratioPos ..)) f) m ?_
  rw [←sum_mul,←sum_mul,←mul_assoc,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right d (ratioPos ..)) f
#print axioms endBound
end
end Short2755.Primary.RootGame.Alias29.Reentry.ChainBins
