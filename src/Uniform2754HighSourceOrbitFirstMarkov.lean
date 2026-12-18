import Uniform2754HighSourceOrbitFirstMoment
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 20000
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
variable (k : Fin 3)
theorem allotCost {a : Fin n} {i : ℕ} {x : ℤ}
    (m : Many.marker f p t 64 i x a) (hi : i < 4) :
    (allotment f p t 4 64 a).card ≤ (2:ℕ)^(4-i) := by
  let s := size (4-i-1)
  have sub : allotment f p t 4 64 a ⊆ Ico ((2*x-1)*s) ((2*x+1)*s) := by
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

theorem ticketCharge {a : Fin n} {b : Bucket n} :
    tilt^(allotment f (Event.tapes k b) t 4 64 a).card ≤ axis f k t (b a) := by
  rcases (allotment f (Event.tapes k b) t 4 64 a).eq_empty_or_nonempty with z|⟨y,hy⟩
  · rw [z,card_empty,pow_zero]
    exact axisLo _ _
  obtain ⟨i,hi,x,m,_⟩ := (mem_filter.mp hy).2
  have hit : touched f k t i x (b a) := m.2.2
  have bound := pow_le_pow_right₀ tiltLo (allotCost m hi)
  refine bound.trans ?_
  have v : activeCost f k t i x (b a) ≤
      ∑ j∈range 4,∑ z∈bar j,activeCost f k t j z (b a) := by
    refine le_trans ?_ (single_le_sum (f:=fun j => ∑ z∈bar j,activeCost f k t j z (b a))
      (fun _ _ => sum_nonneg fun _ _ => activeLo _ _ _ _) (mem_range.mpr hi))
    exact single_le_sum (fun _ _ => activeLo _ _ _ _) (mem_Icc.mpr ⟨m.1,m.2.1⟩)
  rw [activeCost,show Masks.ind (touched f k t i x (b a))=1 from if_pos hit,mul_one,bump] at v
  unfold axis
  linarith only [v]

def minArea (n t : ℕ) := 1024 - Wave.window n (firstU n) (46-(t+4)) 1024
def longRate (n t : ℕ) := ((11:ℚ)/4)^n / tilt^(minArea n t)

theorem longRateBound (f : FrameOf) (lo : 29 ≤ n) (hi : n ≤ 73) (l : 12 ≤ t) (u : t ≤ 37) :
    probability (fun b : Bucket n => Many.roots f (Event.tapes k b) t (46-t) 64) ≤
    longRate n t := by
  have pos : 0 < tilt := lt_of_lt_of_le zero_lt_one tiltLo
  unfold longRate probability
  rw [le_div_iff₀ (by positivity),mul_comm,←avgTimes]
  refine le_trans (b:=avg (fun b : Bucket n => ∏ a,axis f k t (b a))) (avgMono ?_) ?_
  · intro b
    have g (a : Fin n) : 0 ≤ axis f k t (b a) := zero_le_one.trans (axisLo _ _)
    unfold Masks.ind
    split
    · rename_i r
      rw [mul_one]
      have z := allWindows (h:=4) lo hi l r (by decide) (by omega) (by decide)
      rw [Wave.residual,if_neg (by omega),show ((64:ℤ)*size 4).toNat=1024 by decide] at z
      refine le_trans (pow_le_pow_right₀ tiltLo z) ?_
      rw [←prod_pow_eq_pow_sum]
      exact prod_le_prod (fun _ _ => by positivity) (fun _ _ => ticketCharge _)
    rw [mul_zero]
    exact prod_nonneg (fun a _ => g a)
  rw [independent (fun _ : Fin n => axis f k t),prod_const,card_univ,Fintype.card_fin]
  apply pow_le_pow_left₀ _ (meanCost k l u)
  refine le_trans (b:=1) zero_le_one ?_
  rw [←avgConst (A:=Ticket) 1]
  exact avgMono fun r => axisLo _ r
#print axioms longRateBound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
