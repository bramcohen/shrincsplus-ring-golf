import Uniform2754HighSourceRoot
import Uniform2754HighSourceTight
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Contacts Finset Batch PhysicalRanks
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
section
variable (k : Fin 3)


def offHits (t : ℕ) (s : Site) (o : Fin (Event.width k)) :=
  (hits k t s).filter (fun x => x.1≠o)
def reducedIndex (o : Fin (Event.width k)) (t : ℕ) (x : Core k) :=
  if o.val < x.1.val then initialIndex k t x - 2049*(2^t/2049)
  else initialIndex k t x

theorem compressed (o : Fin (Event.width k)) (t : ℕ) (x : Core k) (ne : x.1≠o) :
    reducedIndex k o t x + 2049*(2^t/2049) < Event.width k * 2^t ∧
    reducedIndex k o t x % 2049 = initialIndex k t x % 2049 ∧
    (o.val < x.1.val ↔ o.val*2^t ≤ reducedIndex k o t x) := by
  have z := initialLimit k t x
  unfold reducedIndex
  split
  · rename_i a
    have u := Nat.mul_le_mul_right (2^t) a
    rw [Nat.succ_mul] at u
    have v : x.1.val * 2^t ≤ initialIndex k t x := Nat.le_add_right _ _
    omega
  rename_i a
  have b : x.1.val<o.val := by omega
  have q : initialIndex k t x < o.val*2^t := flatten_lt b _
  have u := Nat.mul_le_mul_right (2^t) o.isLt
  rw [Nat.succ_mul] at u
  omega

theorem offCount {t : ℕ} (ht : t≤44) (s : Site) (o : Fin (Event.width k)) :
    (offHits k t s o).card * (Event.width k * 2^t) ≤
    Fintype.card (Core k) * ((Event.width k * 2^t +2048)/2049 - 2^t/2049) := by
  let V := (Event.width k * 2^t+2048)/2049-2^t/2049
  let D := Fin (Event.width k) × Bits t
  have card : (univ : Finset D).card = Event.width k * 2^t := by simp [D]
  change _ ≤ Fintype.card (Core k) * V
  rw [←card_univ (α:=Core k),←card_range V,←card_product,←card,←card_product]
  apply card_le_card_of_injOn (fun z => (fillRoot k z.1 z.2,reducedIndex k o t z.1/2049))
  · intro z hz
    refine mem_product.mpr ⟨mem_univ _,mem_range.mpr ?_⟩
    have l := (compressed k o t z.1 (mem_filter.mp (mem_product.mp hz).1).2).1
    dsimp only [V]; omega
  intro x hx y hy eq
  have q : reducedIndex k o t x.1/2049=reducedIndex k o t y.1/2049 :=
    congrArg (fun z => z.2) eq
  obtain ⟨xhit,xn⟩ := mem_filter.mp (mem_product.mp hx).1
  obtain ⟨yhit,yn⟩ := mem_filter.mp (mem_product.mp hy).1
  have pos := congrArg Fin.val (((mem_filter.mp xhit).2).trans ((mem_filter.mp yhit).2).symm)
  rw [initialPosition,initialPosition] at pos
  obtain ⟨_,a1,b1⟩ := compressed k o t x.1 xn
  obtain ⟨_,a2,b2⟩ := compressed k o t y.1 yn
  have e : reducedIndex k o t x.1=reducedIndex k o t y.1 := by omega
  have same : initialIndex k t x.1=initialIndex k t y.1 := by
    have keep (w : Core k) (h : o.val<w.1.val) : 2049*(2^t/2049) ≤ initialIndex k t w := by
      have z := Nat.mul_le_mul_right (2^t) h
      rw [Nat.succ_mul] at z
      unfold initialIndex
      omega
    by_cases h : o.val<x.1.1.val
    · have j := b2.mpr (e ▸ b1.mp h)
      have k1 := keep _ h
      have k2 := keep _ j
      simp only [reducedIndex,if_pos h,if_pos j] at e
      omega
    have j : ¬o.val<y.1.1.val := fun w => h (b1.mpr (e.symm ▸ b2.mp w))
    simpa only [reducedIndex,if_neg h,if_neg j] using e
  obtain ⟨a,bits⟩ := initialUnique k t x.1 y.1 same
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

#print axioms offCount
end

variable (k : Fin 3)

theorem offMean (o : Fin (Event.width k)) :
    probability (fun y => Event.owner k y≠o) = ((Event.width k-1:ℕ):ℚ) / Event.width k := by
  unfold probability
  rw [ticketAxes k (fun u _ _ => Masks.ind (u≠o))]
  simp only [avgConst]
  have e (u : Fin (Event.width k)) : Masks.ind (u≠o)=1-(if u=o then 1 else 0) := by
    by_cases t : u=o <;> simp [Masks.ind,t]
  rw [avg,Nat.cast_sub (Event.limits k).1]
  simp [e,sum_sub_distrib]

theorem offRatio {t : ℕ} (hi : t≤44) (s : Site) (o : Fin (Event.width k)) :
    probability (fun y => (Event.path k y).site t=s ∧ Event.owner k y≠o) ≤
    (((Event.width k * 2^t+2048)/2049 - 2^t/2049:ℕ):ℚ) / ((Event.width k:ℚ)*2^t) := by
  have d (x : Ticket) : (Event.path k x).site t = (routeOf k (draw k x).1).site t :=
    (drawSite k x t hi).symm
  have q (x : Ticket) : Event.owner k x = (draw k x).1.1 := rfl
  have : Nonempty (Paths.Vector11 × Column × Event.Other k) :=
    Nonempty.map (fun z => (draw k z).2) (inferInstance : Nonempty Ticket)
  unfold probability
  rw [avgCongr (draw k),avgProd]
  simp only [d,q,Equiv.apply_symm_apply,avgConst]
  have hpos : 0 < (Fintype.card (Core k) : ℚ) := by
    rw [coreSize]; have hp := (Event.limits k).1; positivity
  have iEq (x : Core k) : Masks.ind ((routeOf k x).site t=s ∧ x.1≠o) =
      if (routeOf k x).site t=s ∧ x.1≠o then (1:ℚ) else 0 := by unfold Masks.ind; split_ifs <;> rfl
  rw [avg]
  simp only [iEq]
  have pos := (Event.limits k).1
  rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one,div_le_div_iff₀ hpos (by positivity),mul_comm _ (Fintype.card (Core k):ℚ)]
  have h := offCount k hi s o
  unfold offHits hits at h
  rw [filter_filter] at h
  exact_mod_cast h

theorem scaledOff {r t : ℕ} (lo : r≤t) (hi : t≤44) (wide : 1024 < Event.width k*2^t)
    (s : Site) (o : Fin (Event.width k)) :
    probability (fun y => (Event.path k y).site t=s ∧ Event.owner k y≠o) ≤
      probability (fun y => Event.owner k y≠o) * (degreeScale k.val r/2048) := by
  have c : noncentral (Event.width k) t ≤ degreeScale k.val r := scaleCovers k lo (by omega)
  refine (offRatio k hi s o).trans (le_trans (le_of_eq ?_)
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right c (by norm_num : (0:ℚ)≤2048)) (probNN _)))
  rw [offMean]
  unfold noncentral
  dsimp only
  rw [if_pos wide,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  have hp : 0 < Event.width k-1 := by fin_cases k <;> decide
  have hq := (Event.limits k).1
  field_simp

theorem lateOff {t : ℕ} (lo : 19≤t) (hi : t≤44) (s : Site) (o : Fin (Event.width k)) :
    probability (fun y => (Event.path k y).site t=s ∧ Event.owner k y≠o) ≤
      probability (fun y => Event.owner k y≠o) / 2048 := by
  have pow := Nat.pow_le_pow_right (by decide : 0<2) lo
  have width := Nat.le_mul_of_pos_left (2^t) (Event.limits k).1
  have h := scaledOff k lo hi (by norm_num at pow;omega) s o
  have z : degreeScale k.val 19 = 1 := scaleLate k ⟨19,by decide⟩ le_rfl
  rw [z,mul_one_div] at h
  exact h
#print axioms scaledOff
#print axioms lateOff
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
