import Uniform2754HighSourceOrbitFirstPricing

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 20000
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
def tilt58 : ℚ := 59/50
def bump58 (i : ℕ) := tilt58^(2^(4-i):ℕ) - 1
theorem tiltLo58 : 1 ≤ tilt58 := by norm_num [tilt58]
theorem bumpLo58 (i : ℕ) : 0 ≤ bump58 i := sub_nonneg.mpr (one_le_pow₀ tiltLo58)

variable (k : Fin 3)
def activeCost58 (f : FrameOf) (k : Fin 3) (t i : ℕ) (x : ℤ) (r : Ticket) :=
    bump58 i * Masks.ind (touched f k t i x r)
def bar58 (i : ℕ) := Icc (0:ℤ) (58*size i)
def axis58 (f : FrameOf) (k : Fin 3) (t : ℕ) (r : Ticket) :=
  1 + ∑ i∈range 4, ∑ x∈bar58 i, activeCost58 f k t i x r

theorem activeLo58 (i : ℕ) (x : ℤ) (r : Ticket) : 0 ≤ activeCost58 f k t i x r := by
  unfold activeCost58 Masks.ind
  split <;> simp [bumpLo58]
theorem axisLo58 (r : Ticket) : 1 ≤ axis58 f k t r := by
  apply le_add_of_nonneg_right
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => activeLo58 _ _ _ _

theorem meanCost58 (l : 12 ≤ t) (u : t ≤ 37) :
    avg (axis58 f k t) ≤ 433/250 := by
  unfold axis58
  rw [avgPlus,avgConst,averageSum]
  refine le_trans (b:=1+∑ i∈range 4, ((58*size i+1:ℤ):ℚ)*(bump58 i*(1/2048))) ?_ ?_
  · apply add_le_add_right
    apply sum_le_sum
    intro i hi
    have small := mem_range.mp hi
    rw [averageSum]
    have eq : ((bar58 i).card:ℚ) = ((58*size i+1:ℤ):ℚ) := by
      rw [bar58,Int.card_Icc,sub_zero]
      exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ 58*size i+1 by have := size_pos i;omega)
    rw [←eq,←nsmul_eq_mul,←sum_const]
    apply sum_le_sum
    intro x _
    unfold activeCost58
    rw [avgTimes]
    exact mul_le_mul_of_nonneg_left (atMostOne k _ _ (by omega) (by omega)) (bumpLo58 _)
  norm_num [sum_range_succ,bump58,tilt58,size]

theorem allotCost58 {a : Fin n} {i : ℕ} {x : ℤ}
    (m : Many.marker f p t 58 i x a) (hi : i < 4) :
    (allotment f p t 4 58 a).card ≤ (2:ℕ)^(4-i) := by
  let s := size (4-i-1)
  have sub : allotment f p t 4 58 a ⊆ Ico ((2*x-1)*s) ((2*x+1)*s) := by
    intro y hy
    obtain ⟨j,hj,z,u,b⟩ := (mem_filter.mp hy).2
    obtain ⟨rfl,rfl⟩ := Many.one m u (by decide) (by decide) hi hj
    exact mem_Ico.mpr b
  refine (card_le_card sub).trans ?_
  rw [Int.card_Ico,←sub_mul,show (2*x+1)-(2*x-1)=2 by omega]
  have eq : 2*s=size (4-i) := by
    have v := size_succ (4-i-1)
    rw [show 4-i-1+1=4-i by omega] at v
    exact v.symm
  rw [eq,size]
  simp

theorem ticketCharge58 {a : Fin n} {b : Bucket n} :
    tilt58^(allotment f (Event.tapes k b) t 4 58 a).card ≤ axis58 f k t (b a) := by
  rcases (allotment f (Event.tapes k b) t 4 58 a).eq_empty_or_nonempty with z|⟨y,hy⟩
  · rw [z,card_empty,pow_zero]
    exact axisLo58 _ _
  obtain ⟨i,hi,x,m,_⟩ := (mem_filter.mp hy).2
  have hit : touched f k t i x (b a) := m.2.2
  have bound := pow_le_pow_right₀ tiltLo58 (allotCost58 m hi)
  refine bound.trans ?_
  have v : activeCost58 f k t i x (b a) ≤
      ∑ j∈range 4,∑ z∈bar58 j,activeCost58 f k t j z (b a) := by
    refine le_trans ?_ (single_le_sum (f:=fun j => ∑ z∈bar58 j,activeCost58 f k t j z (b a))
      (fun _ _ => sum_nonneg fun _ _ => activeLo58 _ _ _ _) (mem_range.mpr hi))
    exact single_le_sum (fun _ _ => activeLo58 _ _ _ _) (mem_Icc.mpr ⟨m.1,m.2.1⟩)
  rw [activeCost58,show Masks.ind (touched f k t i x (b a))=1 from if_pos hit,mul_one,bump58] at v
  unfold axis58
  linarith only [v]

def minArea58 (n t : ℕ) := 928 - Wave.window n (firstU n) (46-(t+4)) 928
def longRate58 (n t : ℕ) := ((433:ℚ)/250)^n / tilt58^(minArea58 n t)

theorem longRateBound58 (f : FrameOf) (lo : 29 ≤ n) (hi : n ≤ 73) (l : 12 ≤ t) (u : t ≤ 37) :
    probability (fun b : Bucket n => Many.roots f (Event.tapes k b) t (46-t) 58) ≤
    longRate58 n t := by
  have pos : 0 < tilt58 := lt_of_lt_of_le zero_lt_one tiltLo58
  unfold longRate58 probability
  rw [le_div_iff₀ (by positivity),mul_comm,←avgTimes]
  refine le_trans (b:=avg (fun b : Bucket n => ∏ a,axis58 f k t (b a))) (avgMono ?_) ?_
  · intro b
    have g (a : Fin n) : 0 ≤ axis58 f k t (b a) := zero_le_one.trans (axisLo58 _ _)
    unfold Masks.ind
    split
    · rename_i r
      rw [mul_one]
      have z := allWindows (h:=4) lo hi l r (by decide) (by omega) (by decide)
      rw [Wave.residual,if_neg (by omega),show ((58:ℤ)*size 4).toNat=928 by decide] at z
      refine le_trans (pow_le_pow_right₀ tiltLo58 z) ?_
      rw [←prod_pow_eq_pow_sum]
      exact prod_le_prod (fun _ _ => by positivity) (fun _ _ => ticketCharge58 _)
    rw [mul_zero]
    exact prod_nonneg (fun a _ => g a)
  rw [independent (fun _ : Fin n => axis58 f k t),prod_const,card_univ,Fintype.card_fin]
  apply pow_le_pow_left₀ _ (meanCost58 k l u)
  refine le_trans (b:=1) zero_le_one ?_
  rw [←avgConst (A:=Ticket) 1]
  exact avgMono fun r => axisLo58 _ r
#print axioms longRateBound58
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
