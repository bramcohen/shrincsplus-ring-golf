import Uniform2754HighSourceWindow
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Contacts Finset Batch PhysicalRanks
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 20000
variable (k : Fin 3)

def initialIndex (t : ℕ) (x : Core k) :=
  x.1.val*2^t + encode t (read (routeOf k x) 0 t)

theorem initialLimit (t : ℕ) (x : Core k) :
    initialIndex k t x < Event.width k * 2^t := flatten_lt x.1.isLt _

theorem initialPosition (t : ℕ) (x : Core k) :
    ((routeOf k x).site t).val = initialIndex k t x % 2049 := by
  have e := position (routeOf k x) 0 t
  rw [zero_add] at e
  exact e

theorem initialUnique (t : ℕ) (x y : Core k) (h : initialIndex k t x=initialIndex k t y) :
    x.1=y.1 ∧ read (routeOf k x) 0 t=read (routeOf k y) 0 t := by
  have m : x.1=y.1 := by
    apply Fin.ext
    unfold initialIndex at h
    rcases lt_trichotomy x.1.val y.1.val with a|a|a
    · have := flatten_lt a (read (routeOf k x) 0 t);omega
    · exact a
    have := flatten_lt a (read (routeOf k y) 0 t);omega
  refine ⟨m,faithful t ?_⟩
  unfold initialIndex at h
  rw [m] at h
  exact Nat.add_left_cancel h

def fillRoot {t : ℕ} (x : Core k) (z : Fin (Event.width k) × Bits t) : Core k :=
  (z.1,(Window.patch k 0 x z.2).2)

theorem rootCount {t : ℕ} (ht : t≤44) (s : Site) :
    (hits k t s).card * (Event.width k * 2^t) ≤
    Fintype.card (Core k) * ((Event.width k * 2^t +2048)/2049) := by
  let V := Event.width k * 2^t
  let D := Fin (Event.width k) × Bits t
  have card : (univ : Finset D).card = Event.width k * 2^t := by
    simp [D]
  have right : (univ : Finset (Core k × Fin ((V+2048)/2049))).card =
      Fintype.card (Core k) * ((Event.width k * 2^t+2048)/2049) := by simp [V]
  let b (x : Core k) : Fin ((V+2048)/2049) :=
    ⟨initialIndex k t x/2049,by have l := initialLimit k t x;unfold V;omega⟩
  rw [←right,←card,←card_product]
  apply card_le_card_of_injOn (fun z => (fillRoot k z.1 z.2,b z.1))
  · exact fun _ _ => mem_univ _
  intro x hx y hy eq
  have q : initialIndex k t x.1/2049=initialIndex k t y.1/2049 :=
    congrArg (fun z => z.2.val) eq
  have pos := congrArg Fin.val (((mem_filter.mp (mem_product.mp hx).1).2).trans
    ((mem_filter.mp (mem_product.mp hy).1).2).symm)
  rw [initialPosition,initialPosition] at pos
  obtain ⟨a,bits⟩ := initialUnique k t x.1 y.1 (by omega)
  have d : Window.patch k 0 x.1 x.2.2=Window.patch k 0 y.1 y.2.2 := by
    have e := congrArg (fun z => z.1.2) eq
    exact Prod.ext a e
  refine Prod.ext (Prod.ext a ?_) (Prod.ext (congrArg (fun z => z.1.1) eq) ?_)
  · funext i
    by_cases h : i.val<t
    · have z := congrFun bits ⟨i.val,h⟩
      simpa only [read,zero_add,routeOf,dif_pos i.isLt] using z
    have z := congrFun (congrArg Prod.snd d) i
    simpa only [Window.patch,zero_add,h,and_false,dif_neg,not_false_eq_true] using z
  rw [←Window.patchBits k (a:=0) (by omega : 0+t≤44) x.1 x.2.2,
      ←Window.patchBits k (a:=0) (by omega : 0+t≤44) y.1 y.2.2,d]

theorem rootBound {t : ℕ} (ht : t≤44) (lo : 1024 < Event.width k * 2^t) (s : Site) :
    (hits k t s).card * 2048 ≤ Fintype.card (Core k) := by
  have div : 2048 ∣ Event.width k * 2^t := by
    rw [Event.width,show 16=(2:ℕ)^4 by decide,←pow_add,←pow_add] at lo ⊢
    apply pow_dvd_pow 2 (m:=11)
    by_contra! a
    have h := Nat.pow_le_pow_right (by decide : 0<2) (show 4+k.val+t≤10 by omega)
    norm_num at h
    omega
  obtain ⟨l,e⟩ := div
  have h := rootCount k ht s
  rw [e] at h lo
  rw [←mul_assoc] at h
  refine Nat.le_of_mul_le_mul_right (h.trans ?_) (show 0<l by omega)
  exact Nat.mul_le_mul_left _ (by omega)

theorem earlyPoint (t : ℕ) (lo : 1024 < Event.width k * 2^t) (hi : t≤44) (s : Site) :
    avg (fun z : Ticket => Masks.ind ((Event.path k z).site t = s)) ≤ 1/2048 := by
  have d (x : Ticket) : (Event.path k x).site t = (routeOf k (draw k x).1).site t :=
    (drawSite k x t hi).symm
  have : Nonempty (Paths.Vector11 × Column × Event.Other k) :=
    Nonempty.map (fun z => (draw k z).2) (inferInstance : Nonempty Ticket)
  rw [avgCongr (draw k),avgProd]
  simp only [d,Equiv.apply_symm_apply,avgConst]
  have h := rootBound k hi lo s
  have hpos : 0 < (Fintype.card (Core k) : ℚ) := by
    rw [coreSize]; have hp := (Event.limits k).1; positivity
  rw [avg]
  have iEq (x : Core k) : Masks.ind ((routeOf k x).site t = s) =
      if (routeOf k x).site t = s then (1:ℚ) else 0 := by unfold Masks.ind; split_ifs <;> rfl
  simp only [iEq]
  rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rw [div_le_div_iff₀ hpos (by norm_num : (0:ℚ)<2048),one_mul]
  exact_mod_cast h
#print axioms earlyPoint
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
