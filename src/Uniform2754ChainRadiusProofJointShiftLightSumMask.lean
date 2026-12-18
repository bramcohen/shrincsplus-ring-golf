import Uniform2754ChainRadiusProofJointShiftLightSmallMenus
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 32000
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty
open PhysicalSum.ChainRim.Duty.LatePair
open PhysicalSum.ChainRim.Duty.LatePair.Joint
set_option exponentiation.threshold 1500000
open PhysicalSum.ChainRim
namespace WideFinal
set_option maxHeartbeats 4500000
open Bands.Cohorts.ChainRim.Narrow.Carry (finalCeiling lastLayer)
open Bands.Cohorts.ChainRim.Adjusted.Tight
open PhysicalSum.ChainRim.PackedRow.MenuDP
set_option maxHeartbeats 7500000
set_option maxRecDepth 44000
open PhysicalSum.ChainRim.PackedRow.MenuDP.Shift
open Wide.History2754.Draws
open Wide.History2754.Draws
open Bands.Cohorts.ChainRim.Adjusted.Tight.FourPool




open Paired.Duty.Numeric

theorem distinctPrefixes :
    ∀ (i j : Bool) (m : Mask) (d e : Fin 4),
      m ∈ Paired.Duty.selected d i j → m ∈ Paired.Duty.selected e i j →
      Partial.due i d m = Partial.due i e m → d=e := by decide +kernel

theorem onePrefix (I : Finset (Fin 4)) (L : Fin 4 → Mask)
    (unique : ∀ d ∈ I, ∀ e ∈ I, L d = L e → d=e)
    (t : Mask) (x : ℕ) :
    (∑ d ∈ I, if L d=t then x else 0) ≤ x := by
  by_cases h : ∃ d ∈ I,L d=t
  · obtain ⟨d,hd,eq⟩ := h
    rw [sum_eq_single_of_mem d hd,if_pos eq]
    intro e he ne
    exact if_neg (fun a => ne (unique e he d hd (a.trans eq.symm)))
  have z : ∀ d ∈ I, (if L d=t then x else 0)=0 :=
    fun d hd => if_neg (fun a => h ⟨d,hd,a⟩)
  rw [sum_eq_zero z]
  exact Nat.zero_le _

theorem singletons (I : Finset (Fin 4)) (L : Fin 4 → Mask)
    (unique : ∀ d ∈ I, ∀ e ∈ I, L d = L e → d=e)
    (F : Fin 4 → ℕ) (x : ℕ) (y : Fin 4 → ℕ)
    (plain : ∀ d ∈ I,L d=∅ → F d ≤ x)
    (due : ∀ d ∈ I,∀ a,L d={a} → F d ≤ y a)
    (rare : ∀ d ∈ I,2 ≤ (L d).card → F d=0) :
    ∑ d ∈ I,F d ≤ x + ∑ a, y a := by
  refine le_trans (b:=∑ d ∈ I, ((if L d=∅ then x else 0) +
    ∑ a : Fin 4, if L d={a} then y a else 0)) (sum_le_sum fun d hd => ?_) ?_
  · by_cases h : L d=∅
    · rw [if_pos h]
      exact (plain d hd h).trans (Nat.le_add_right _ _)
    by_cases b : (L d).card = 1
    · obtain ⟨a,ha⟩ := card_eq_one.mp b
      refine le_trans ?_ (Nat.le_add_left _ _)
      refine le_trans ?_ (single_le_sum (f:=fun z => if L d={z} then y z else 0)
        (fun _ _ => Nat.zero_le _) (mem_univ a))
      rw [if_pos ha]
      exact due d hd a ha
    have c : (L d).card ≠ 0 := fun e => h (card_eq_zero.mp e)
    rw [rare d hd (by omega)]
    exact Nat.zero_le _
  rw [sum_add_distrib]
  refine Nat.add_le_add (onePrefix I L unique _ x) ?_
  rw [sum_comm]
  exact sum_le_sum fun a _ => onePrefix I L unique _ (y a)

#print axioms distinctPrefixes
#print axioms singletons
theorem billOnce (u k e l s q b X Y : ℕ) (i j : Bool) (G : Fin 4 → Mask → ℕ)
    (hq : k+e+l≤5) (hs : s≤k+e+l)
    (hx : ∀ d, ∀ m ∈ Paired.Duty.selected d i j,Partial.due i d m=∅ → G d m ≤ X)
    (hy : ∀ d, ∀ m ∈ Paired.Duty.selected d i j, (Partial.due i d m).card=1 →
      s+b+1≤q ∧ 2≤e+l → G d m ≤ Y)
    (hz : ∀ d, ∀ m ∈ Paired.Duty.selected d i j,2 ≤ (Partial.due i d m).card →
      weight 5 u k (Paired.lanes e l) q b (e+l) s (Partial.due i d m) m * G d m = 0) :
    (∑ d,∑ m ∈ Paired.Duty.selected d i j,
      weight 5 u k (Paired.lanes e l) q b (e+l) s (Partial.due i d m) m * G d m) ≤
      livePrice k e l s * X + dueSum k e l s * Y := by
  let I := (univ : Finset Mask).erase ∅
  let S := fun d => Paired.Duty.selected d i j
  let A := fun d m => weight 5 u k (Paired.lanes e l) q b (e+l) s (Partial.due i d m) m * G d m
  let U := fun m : Mask => univ.filter (fun d => m ∈ S d)
  have sub (d : Fin 4) : S d ⊆ I := by
    intro m hm
    have h : m.Nonempty := ⟨d,(mem_filter.mp (mem_filter.mp hm).1).2⟩
    exact mem_erase.mpr ⟨h.ne_empty,mem_univ _⟩
  have dist : (∑ d,∑ m ∈ S d,A d m) = ∑ m ∈ I,∑ d ∈ U m, A d m := by
    have eq (d : Fin 4) : ∑ m ∈ S d,A d m = ∑ m ∈ I, if m ∈ S d then A d m else 0 := by
      rw [←sum_filter,show I.filter (fun m => m∈S d) = S d by
        ext m
        simp only [mem_filter]
        exact and_iff_right_of_imp (fun h => sub d h)]
    simp only [eq,U,sum_filter]
    rw [sum_comm]
  rw [dist,liveEq _ _ _ _ (by omega) hs,dueEq _ _ _ _ hs,sum_mul,sum_mul]
  let x := fun m : Mask => basisWeight 16 k (Paired.lanes e l) ∅ m s
  let y := fun m (a : Fin 4) => basisWeight 16 k (Paired.lanes e l) {a} m s
  refine le_trans (b:=∑ m ∈ I, (x m*X+∑ a,y m a*Y)) (sum_le_sum fun m hm => ?_) ?_
  · refine singletons (U m) (fun d => Partial.due i d m) ?_ (fun d => A d m)
      (x m*X) (fun a => y m a*Y) ?_ ?_ ?_
    · exact fun d hd f hf => distinctPrefixes i j m d f (mem_filter.mp hd).2 (mem_filter.mp hf).2
    · intro d hd h
      unfold A weight
      rw [if_pos (by omega),h]
      unfold eligibleWeight
      dsimp only
      split
      · exact Nat.mul_le_mul_left _ (hx d m (mem_filter.mp hd).2 h)
      rw [zero_mul];exact Nat.zero_le _
    · intro d hd a h
      unfold A weight
      rw [if_pos (by omega),h]
      unfold eligibleWeight
      simp only [card_singleton]
      split
      · next ok => exact Nat.mul_le_mul_left _ (hy d m (mem_filter.mp hd).2
          (by rw [h,card_singleton]) (by omega))
      rw [zero_mul];exact Nat.zero_le _
    · exact fun d hd => hz d m (mem_filter.mp hd).2
  rw [sum_add_distrib]
  apply Nat.add_le_add
  · exact le_rfl
  simp only [←sum_mul]
  exact Nat.mul_le_mul_right _ (sum_le_sum_of_subset (subset_univ _))

#print axioms billOnce
theorem sumCollection {q : ℕ} {X Y : MenuRate} (ok : SmallMenus q X Y)
    (i : Fin 3) (h j : Bool) (w : Window) (e l : ℕ)
    (good : w.k+w.x+e+l ≤ q) :
    (∑ d,contracted 5 gridUnit i q d h j w e l) ≤
    if w.k+e+l+2 ≤ q then collected X Y w.k e l (h || j) else 0 := by
  have hq := ok.high
  let z := advance w e l
  have zk : z.k=w.k+e+l := rfl
  have zx : z.x=w.x := rfl
  let B := q-z.k
  split
  · next hc =>
    unfold contracted
    dsimp only
    rw [sum_comm]
    unfold collected
    dsimp only
    rw [sumTo_eq]
    refine sum_le_sum fun s hs => ?_
    have hs' : s ≤ w.k+e+l := Nat.le_of_lt_succ (mem_range.mp hs)
    let G := fun (d : Fin 4) (m : Mask) => cached gridUnit q d z s m (Partial.due h d m).card
    refine billOnce (Event.width i) w.k e l s q B _ _ h j G
      (by omega) hs' ?_ ?_ ?_
    · intro d m hm em
      obtain ⟨a,b,c⟩ := firstOrDue d h j m hm em
      unfold G
      rw [em,card_empty,a,b]
      exact ok.live d z s m c (by omega) (by omega) (by omega)
    · intro d m hm em elig
      unfold G
      unfold B at elig
      rw [em,if_pos (show 2 ≤ e+l ∧ s+1 ≤ w.k+e+l by omega)]
      exact ok.due d z s m (mem_filter.mp (mem_filter.mp hm).1).2 (by omega)
          (by omega) (by omega) (by omega)
    intro d m hm em
    simp [weight,eligibleWeight,show e+l≤5 by omega,show ¬(Partial.due h d m).card*2≤e+l by omega]

  · next hc =>
    refine le_of_eq (sum_eq_zero fun d _ => ?_)
    have u := smallCollection ok i d h j w e l good
    rw [if_neg hc] at u
    exact Nat.eq_zero_of_le_zero u

#print axioms sumCollection
end WideFinal
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius

