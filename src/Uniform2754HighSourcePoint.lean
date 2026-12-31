import Alias29ContactsTrace
import Alias29ContactsDrawAll
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Finset Contacts Batch PhysicalRanks
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 15000

variable (k : Fin 3)
def patch (a : ℕ) (x : Core k) (b : Bits 11) : Core k :=
  (x.1,fun i => if h : a ≤ i.val ∧ i.val < a+11 then b ⟨i.val-a,by omega⟩ else x.2 i)

theorem patchBits {a : ℕ} (h : a+11 ≤ 44) (x : Core k) (b : Bits 11) :
    read (routeOf k (patch k a x b)) a 11 = b := by
  funext i
  simp only [read,routeOf,dif_pos (show a+i.val < 44 by omega),patch,
    dif_pos (show a ≤ a+i.val ∧ a+i.val<a+11 by omega),Nat.add_sub_cancel_left]

theorem patchStart (a : ℕ) (x : Core k) (b : Bits 11) (n : ℕ) (hn : n ≤ a) :
    (routeOf k (patch k a x b)).site n = (routeOf k x).site n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Path.follows,Path.follows,ih (by omega)]
    congr 1
    simp only [routeOf,patch]
    split
    · rw [dif_neg (by omega)]
    rfl

def hits (t : ℕ) (s : Site) := univ.filter (fun x : Core k => (routeOf k x).site t = s)
theorem hitsBound {a : ℕ} (ha : a+11 ≤ 44) (s : Site) :
    (hits k (a+11) s).card * 2048 ≤ Fintype.card (Core k) := by
  rw [show 2048 = Fintype.card (Bits 11) from (bitCount 11).symm,
    ←card_univ,←card_product,←card_univ]
  apply card_le_card_of_injOn (fun z => patch k a z.1 z.2)
  · exact fun _ _ => mem_univ _
  intro x hx y hy he
  dsimp only at he
  have same : (routeOf k x.1).site a = (routeOf k y.1).site a := by
    rw [←patchStart k a x.1 x.2 a le_rfl,←patchStart k a y.1 y.2 a le_rfl,he]
  have finalEq : (routeOf k x.1).site (a+11) = (routeOf k y.1).site (a+11) :=
    ((mem_filter.mp (mem_product.mp hx).1).2).trans ((mem_filter.mp (mem_product.mp hy).1).2).symm
  have sameBits := intervalBits same finalEq
  refine Prod.ext ?_ ?_
  · refine Prod.ext ?_ ?_
    · have e := congrArg Prod.fst he
      exact e
    funext i
    by_cases h : a ≤ i.val ∧ i.val<a+11
    · have e := bitsAt sameBits h.1 h.2
      simpa only [routeOf,dif_pos i.isLt] using e
    have e := congrFun (congrArg Prod.snd he) i
    simpa only [patch,dif_neg h] using e
  rw [←patchBits k ha x.1 x.2,←patchBits k ha y.1 y.2,he]

theorem pointAt (t : ℕ) (lo : 11≤t) (hi : t≤44) (s : Site) :
    avg (fun z : Ticket => Masks.ind ((Event.path k z).site t = s)) ≤ 1/2048 := by
  have d (x : Ticket) : (Event.path k x).site t = (routeOf k (draw k x).1).site t :=
    (drawSite k x t hi).symm
  have : Nonempty (Paths.Vector11 × Column × Event.Other k) :=
    Nonempty.map (fun z => (draw k z).2) (inferInstance : Nonempty Ticket)
  rw [avgCongr (draw k),avgProd]
  simp only [d,Equiv.apply_symm_apply,avgConst]
  have h := hitsBound k (a:=t-11) (by omega) s
  rw [Nat.sub_add_cancel lo] at h
  have hpos : 0 < (Fintype.card (Core k) : ℚ) := by
    rw [coreSize]; have hp := (Event.limits k).1; positivity
  rw [avg]
  have iEq (x : Core k) : Masks.ind ((routeOf k x).site t = s) =
      if (routeOf k x).site t = s then (1:ℚ) else 0 := by unfold Masks.ind; split_ifs <;> rfl
  simp only [iEq]
  rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rw [div_le_div_iff₀ hpos (by norm_num : (0:ℚ)<2048),one_mul]
  exact_mod_cast h
#print axioms pointAt
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource

-- rss41003
