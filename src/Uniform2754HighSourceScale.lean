import Uniform2754HighSourceOff
import Uniform2754HighSourceTight
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Contacts Finset Batch PhysicalRanks
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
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
