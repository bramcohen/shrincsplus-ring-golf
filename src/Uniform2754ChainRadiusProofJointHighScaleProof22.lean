import Uniform2754ChainRadiusProofJointHighScale22
import Uniform2754ChainRadiusProofJointFrontAllProof22
import Uniform2754ChainRadiusProofJointAllMasks22
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.PackedRow
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open Wide.History2754.Draws Signed
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000


open Polynomial





namespace MenuDP
namespace BatchMenu
namespace Scalar
namespace Direct

section
variable {L R rank : ℕ} {V : ℕ → ℕ → Ticket} {T : Recipe} {w : Stream}
theorem splitAbove {h k a d n : ℕ} (hd : rank+n ≤ d)
    (down : T.down h < rank)
    (ht : ∀ b,fee L R (V h b) = a)
    {lower : WarmMini.Row} (before : Realize L R V T w (T.down h) lower) :
    (∑ m ∈ range ((k+h-1)/h+1),roundUp m 1 m.factorial *
          jump L R (V h) (if k ≤ m*h then (fun b => w b R)
            else table L R V T w d (T.down h) (k-m*h)) m n) =
      WarmMini.split h k n a lower (min n ((k+h-1)/h)) := by
  rw [splitEq]
  rw [← Finset.sum_subset (s₁:=range (min n ((k+h-1)/h)+1))
      (s₂:=range ((k+h-1)/h+1)) (range_mono (by omega)) (f:=fun m =>
        roundUp m 1 m.factorial * jump L R (V h) (if k ≤ m*h then (fun b => w b R)
            else table L R V T w d (T.down h) (k-m*h)) m n) ?_]
  · apply sum_congr rfl
    intro m hm
    have mn : m ≤ n := by rw [mem_range] at hm;omega
    rw [jumpClosed _ _ ht,if_pos mn,←mul_assoc]
    by_cases e : k ≤ m*h
    · simp only [if_pos e,Nat.sub_eq_zero_of_le e]
      have eq := before d 0 (n-m) (by omega)
      cases d with
      | zero => omega
      | succ d =>
        rw [table,step,if_pos rfl] at eq
        rw [eq]
    rw [if_neg e,before _ _ _ (by omega)]
  intro m hm hn
  rw [mem_range] at hm hn
  rw [jumpClosed _ _ ht,if_neg (by omega),mul_zero]

#print axioms splitAbove

theorem realizeAbove {z h a : ℕ} {M : WarmMini.Draw} {lower : WarmMini.Row}
    (hh : 0 < h) (down : T.down h < rank)
    (hw : ∀ m,w m R = WarmMini.unit m 0)
    (ht : ∀ b,fee L R (V h b) = a)
    (hq : ∀ k,T.quote h k = mode z h k)
    (hm : ∀ b k (g : ℕ → ℕ),M g k =
      ∑ i ∈ T.bands h,WarmMini.draw i k (fee L R (V i b)) g)
    (before : Realize L R V T w (T.down h) lower) :
    ∀ d k n,rank+n < d → table L R V T w d h k n = WarmMini.row z h a M lower n k := by
  intro d k n hd
  induction d generalizing n k with
  | zero => omega
  | succ d ih =>
    rw [table,canonicalEq,rowEq]
    unfold step WarmMini.body
    by_cases hk : k=0
    · simp only [if_pos hk,hw]
    simp only [if_neg hk,hq,mode]
    by_cases h1 : (z >>> (2*(k-1))) % 4=1
    · simp only [if_pos h1]
      cases n with
      | zero => simp [jump]
      | succ n =>
        simp only [Nat.succ_ne_zero,if_false,Nat.add_sub_cancel,hm n]
        apply sum_congr rfl
        intro i _
        rw [jump,jump,ih _ _ (by omega)]
        simp only [WarmMini.draw,viaMini,roundUp,pow_one]
        rfl
    simp only [if_neg h1]
    by_cases h2 : (z >>> (2*(k-1))) % 4=2
    · simp only [if_pos h2]
      have le : k ≤ (k+h-1)/h*h := by
        have e := Nat.mod_add_div (k+h-1) h
        have r := Nat.mod_lt (k+h-1) hh
        rw [Nat.mul_comm]
        omega
      rw [if_pos le]
      exact splitAbove (by omega) down ht before
    simp only [if_neg h2,hw]

#print axioms realizeAbove

end
namespace Neck22
variable (L B : ℕ) (big : Bool) (s : Fin 4)
theorem full510 (hs : s ≠ 0) : ∀ d k n,255+n < d → table L B (costs big s) (shape big s) one d 510 k n = WarmMini.Neck22.d510 B n k := by
  have lo : (shape big s).down 510 = 254 := by fin_cases s <;> cases big <;> decide +kernel
  unfold WarmMini.Neck22.d510
  refine realizeAbove (rank:=255) (by decide) (by rw [lo];decide) (fun _ => rfl)
    (price510 L B big s) (quoteRow big s _ _ (by decide) ?_) ?_ ?_
  · intro k
    fin_cases s
    · exact (hs rfl).elim
    all_goals rfl
  · intro b k g
    have bands : (shape big s).bands 510 = ({2,6,14,30,62,126,254,510} : Finset ℕ) := by fin_cases s <;> cases big <;> decide +kernel
    rw [bands,Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_singleton]
    simp only [price2 L B big s,price6 L B big s,price14 L B big s,price30 L B big s,price62 L B big s,price126 L B big s,price254 L B big s,price510 L B big s,add_assoc]
  · rw [lo]
    exact valid254 L B big s hs


theorem fullCard (hs : s ≠ 0) (n : ℕ) (hn : n ≤ 22) :
    earlyCard L big s n B = WarmMini.Neck22.pay B s.val n := by
  have h : Draws.ceiling 8 (pile s) = 510 := by fin_cases s <;> decide +kernel
  have k : Wide.demand 22 (Ordinary2754.cap 22) 28 s 8 - 22 * (2^(s.val+1)-2) =
      (if s.val=1 then 391 else if s.val=2 then 308 else 138) := by
    fin_cases s
    · exact (hs rfl).elim
    all_goals decide +kernel
  unfold earlyCard Join.cards
  dsimp only
  simp_rw [unroll]
  rw [k,←tableEq]
  unfold pile at h
  rw [h]
  exact full510 L B big s hs 521 _ n (by omega)

end Neck22
namespace Pilot22Small
theorem maxBasic (L B n c : ℕ) (hn : n ≤ 22) :
    BatchMenu.front L 22 0 c (∅ : Mask) false n B = WarmMini.Pilot22.pay B n := by
  have base : frontLayer L 22 0 (∅ : Mask) false = one := by
    have xs : earlySlots (∅ : Mask) 0 [0,1,2,3] = [] := by decide +kernel
    rw [frontLayer,xs,wordLayer]
  simp only [BatchMenu.front,Pi.add_apply,BatchMenu.first,Bool.false_eq_true,if_false,if_true,
    times,←tableEq,base]
  have cc : c * (2^((0:Fin 4).val+1)-2) = 0 := by simp
  have e : Second.need 22 (Ordinary2754.cap 22) (28+(0:Fin 4).val+1) 512 = 419 := by decide +kernel
  have f : 256 - Wave.window 22 (Ordinary2754.cap 22) (36-(28+(0:Fin 4).val+1)) 256 - 22*2 = 179 := by decide +kernel
  simp only [cc,Nat.sub_zero,e,f]
  have layer : (program 22 0).depth = 521 := rfl
  rw [layer]
  have near := valid0x254 L B 521 419 n (by omega)
  cases n with
  | zero =>
    rw [transfer,mul_zero,add_zero,WarmMini.Pilot22.pay]
    exact near
  | succ n =>
    rw [transfer,WarmMini.Pilot22.pay,←tableEq]
    change table L B (costs false) (shape false) one 521 254 419 (n+1) +
      WarmMini.coeff * (fee L B (advanceCost 22 false (anchor 0) n) *
        table L B (costs true) (shape true) one 521 254 179 n) = _
    rw [near,endPrice,valid1x254 L B 521 179 n (by omega)]

end Pilot22Small
namespace Pilot22Big
theorem maxBasic (L B n c : ℕ) (hn : n ≤ 22) :
    BatchMenu.front L 22 0 c (∅ : Mask) true n B = WarmMini.Pilot22.pay B n := by
  have base : frontLayer L 22 0 (∅ : Mask) true = one := by
    have xs : earlySlots (∅ : Mask) 0 [0,1,2,3] = [] := by decide +kernel
    rw [frontLayer,xs,wordLayer]
  simp only [BatchMenu.front,Pi.add_apply,BatchMenu.first,Bool.false_eq_true,if_false,if_true,
    times,←tableEq,base]
  have cc : c * (2^((0:Fin 4).val+1)-2) = 0 := by simp
  have e : Second.need 22 (Ordinary2754.cap 22) (28+(0:Fin 4).val+1) 512 = 419 := by decide +kernel
  have f : 256 - Wave.window 22 (Ordinary2754.cap 22) (36-(28+(0:Fin 4).val+1)) 256 - 22*2 = 179 := by decide +kernel
  simp only [cc,Nat.sub_zero,e,f]
  have layer : (program 22 0).depth = 521 := rfl
  rw [layer]
  have near := valid0x254 L B 521 419 n (by omega)
  cases n with
  | zero =>
    rw [transfer,mul_zero,add_zero,WarmMini.Pilot22.pay]
    exact near
  | succ n =>
    rw [transfer,WarmMini.Pilot22.pay,←tableEq]
    change table L B (costs false) (shape false) one 521 254 419 (n+1) +
      WarmMini.coeff * (fee L B (advanceCost 22 true (anchor 0) n) *
        table L B (costs true) (shape true) one 521 254 179 n) = _
    rw [near,endPrice,valid1x254 L B 521 179 n (by omega)]

end Pilot22Big

namespace Twist22
open WarmMini.Neck22 Join
theorem maxBasic (L B n c : ℕ) (big : Bool) (hn : n ≤ 22) :
    BatchMenu.front L 22 0 c (∅ : Mask) big n B = WarmMini.Pilot22.pay B n := by
  cases big
  · exact Pilot22Small.maxBasic L B n c hn
  exact Pilot22Big.maxBasic L B n c hn

end Twist22
end Direct
end Scalar
end BatchMenu
end MenuDP
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.PackedRow
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000

open Bands.Cohorts.Early
variable {n : ℕ} {g : Fin n → Status} {i : Fin 3} {m : Mask} {d : Fin 4}
    {choose : Guide} {r : Fin n → Choice}

open PackedRow
namespace Duty
open Wide.History2754.Draws
local notation "T" => afterwards 7 g defer r

namespace LatePair
namespace Joint
open MenuDP MenuDP.BatchMenu MenuDP.BatchMenu.Join MenuDP.BatchMenu.Scalar.Direct
open WarmMini.Neck22
set_option maxHeartbeats 6000000
set_option maxRecDepth 26000
set_option exponentiation.threshold 150000

theorem braidAll22 (L B : ℕ) (big : Bool) (l : List (Fin 4)) (h : ∀ i ∈ l,i ≠ 0)
    (n : ℕ) (hn : n ≤ 22) :
    Join.roll (fun i => (Neck22.earlyCard L big i,Neck22.earlyCard L big i)) l n B =
      braid B l n := by
  induction l generalizing n with
  | nil => rfl
  | cons i l ih =>
    rw [Join.roll,braid]
    apply Twist22.twistEq
    · exact fun j hj => ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) j (hj.trans hn)
    exact fun j hj => Neck22.fullCard L B big i (h i (by simp)) j (hj.trans hn)

theorem allCost22 (L B c : ℕ) (m : Mask) (big : Bool) (k : Fin 8)
    (e : earlySlots m 0 [0,1,2,3] = positions k) (n : ℕ) (hn : n ≤ 22) :
    BatchMenu.front L 22 0 c m big n B = WarmMini.Neck22.cost B (positions k) n := by
  rw [Join.frontEq,frontLayer,e,Join.rolled _ _ _ _ _ (Join.initial L 22 big)]
  apply Twist22.twistEq
  · have h : ∀ k : Fin 8, ∀ i : Fin 4,i ∈ positions k → i ≠ 0 := by decide +kernel
    exact fun j hj => braidAll22 L B big _ (h k) j (hj.trans hn)
  exact fun j hj => Twist22.maxBasic L B j c big (hj.trans hn)

theorem allCostLe22 (m : Mask) (big : Bool) (k : Fin 8)
    (e : earlySlots m 0 [0,1,2,3] = positions k) (n j : ℕ) (hn : n ≤ 22) (hj : j ≤ n) :
    initialRows 22 0 14 m big n 0 j * 1000000 ≤
      initialRows 22 0 14 {0} big n 0 j * WarmMini.Neck22.byDegree n k := by
  obtain ⟨a,b⟩ := WarmMini.Neck22.allCosts ⟨n,by omega⟩ k
  have fit : BatchMenu.front n 22 0 14 m big n 1 < BatchMenu.radix n := by
    rw [allCost22 _ _ _ _ _ _ e _ hn]
    exact a
  rw [frontRead _ _ _ _ _ _ _ hj fit,pull,allCost22 _ _ _ _ _ _ e _ hn,zero_mul,zero_add]
  have v := b ⟨j,by omega⟩ hj
  cases big
  · rw [Pilot22Small.everyRow _ _ _ hn hj]; exact v
  rw [Pilot22Big.everyRow _ _ _ hn hj]; exact v

#print axioms allCostLe22
end Joint
end LatePair
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
