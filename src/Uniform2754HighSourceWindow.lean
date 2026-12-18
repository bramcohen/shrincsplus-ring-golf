import Uniform2754HighSourceContacts
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Finset Contacts Batch PhysicalRanks
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 15000
namespace Window
variable (k : Fin 3) {width : ℕ} {R : Type} [Fintype R]

def patch (a : ℕ) (x : Core k) (b : Bits width) : Core k :=
  (x.1,fun i => if h : a ≤ i.val ∧ i.val < a+width then b ⟨i.val-a,by omega⟩ else x.2 i)

theorem patchBits {a : ℕ} (h : a+width ≤ 44) (x : Core k) (b : Bits width) :
    read (routeOf k (patch k a x b)) a width = b := by
  funext i
  simp only [read,routeOf,dif_pos (show a+i.val < 44 by omega),patch,
    dif_pos (show a ≤ a+i.val ∧ a+i.val<a+width by omega),Nat.add_sub_cancel_left]

theorem patchStart (a : ℕ) (x : Core k) (b : Bits width) (n : ℕ) (hn : n ≤ a) :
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

theorem prefixCount (limit : width ≤ 11) {a : ℕ} (ha : a+width ≤ 44) (s : Site) (P : Core k × R → Prop)
    (stable : ∀ x (b : Bits width), P x → P (patch k a x.1 b,x.2)) :
    (univ.filter (fun x => P x ∧ (routeOf k x.1).site (a+width)=s)).card * (2^width) ≤
    (univ.filter P).card := by
  rw [show (2^width) = Fintype.card (Bits width) from (bitCount width).symm,←card_univ,←card_product]
  apply card_le_card_of_injOn (fun z => (patch k a z.1.1 z.2,z.1.2))
  · intro z hz
    exact mem_filter.mpr ⟨mem_univ _,stable _ _ (mem_filter.mp (mem_product.mp hz).1).2.1⟩
  intro x hx y hy eq
  have he := congrArg Prod.fst eq
  change patch k a x.1.1 x.2 = patch k a y.1.1 y.2 at he
  have same : (routeOf k x.1.1).site a = (routeOf k y.1.1).site a := by
    rw [←patchStart k a x.1.1 x.2 a le_rfl,←patchStart k a y.1.1 y.2 a le_rfl,he]
  have finalEq : (routeOf k x.1.1).site (a+width) = (routeOf k y.1.1).site (a+width) :=
    ((mem_filter.mp (mem_product.mp hx).1).2.2).trans ((mem_filter.mp (mem_product.mp hy).1).2.2).symm
  have sameBits : read (routeOf k x.1.1) a width = read (routeOf k y.1.1) a width := by
    apply faithful
    have e := congrArg Fin.val finalEq
    rw [position,position,same] at e
    have h := small width (read (routeOf k x.1.1) a width)
    have g := small width (read (routeOf k y.1.1) a width)
    have bound := Nat.pow_le_pow_right (by decide : 0<2) limit
    norm_num at bound
    omega
  refine Prod.ext ?_ ?_
  · have e2 := congrArg Prod.snd eq
    refine Prod.ext ?_ e2
    refine Prod.ext ?_ ?_
    · have e := congrArg Prod.fst he
      exact e
    funext i
    by_cases h : a ≤ i.val ∧ i.val<a+width
    · have e := congrFun sameBits ⟨i.val-a,by omega⟩
      simpa only [read,Nat.add_sub_of_le h.1,routeOf,dif_pos i.isLt] using e
    have e := congrFun (congrArg Prod.snd he) i
    simpa only [patch,dif_neg h] using e
  rw [←patchBits k ha x.1.1 x.2,←patchBits k ha y.1.1 y.2,he]


def rewriteBits (a : ℕ) (x : Ticket) (b : Bits width) :=
  (draw k).symm (patch k a (draw k x).1 b,(draw k x).2)

theorem prefixPoint (limit : width ≤ 11) {a : ℕ} (ha : a+width ≤ 44) (s : Site) (P : Ticket → Prop)
    (stable : ∀ x (b : Bits width), P x → P (rewriteBits k a x b)) :
    avg (fun x => Masks.ind (P x ∧ (Event.path k x).site (a+width)=s)) ≤
      avg (fun x => Masks.ind (P x)) / (2^width) := by
  let Q := fun z => P ((draw k).symm z)
  have h := prefixCount k limit ha s Q (by
    intro x b p
    have t := stable ((draw k).symm x) b p
    simpa only [rewriteBits,Equiv.apply_symm_apply,Q] using t)
  rw [avgCongr (draw k),avgCongr (draw k) (fun x => Masks.ind (P x))]
  simp only [← drawSite k _ _ ha,Equiv.apply_symm_apply,avg,Masks.ind,←sum_filter,
    sum_const,nsmul_eq_mul,mul_one]
  rw [le_div_iff₀ (by positivity : (0:ℚ)<(2^width)),div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast h
#print axioms prefixPoint
end Window
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
