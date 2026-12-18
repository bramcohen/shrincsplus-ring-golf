import Uniform2754HighSourceOrbitFirstAverage
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 3200
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix

theorem trade (a : Fin n) (H : Fin n → ℚ) (W : Site → Fin n → ℚ) (m : Fin n → ℚ)
    (h : ∀ i,0≤H i) (w : ∀ y i,0≤W y i) (b : ∀ i,0 ≤ m i)
    (single : (∑ y,W y a) ≤ H a*m a)
    (other : ∀ y i, i≠a → W y i ≤ H i*m i) :
    (∑ y, ∏ i,W y i) ≤ (∏ i,H i) * ∏ i,m i := by
  rw [←prod_mul_distrib,←mul_prod_erase _ _ (mem_univ a)]
  refine le_trans (b:=(∑ y,W y a)*∏ i∈univ.erase a, H i*m i) ?_
    (mul_le_mul_of_nonneg_right single (prod_nonneg fun i _ => mul_nonneg (h i) (b i)))
  rw [sum_mul]
  refine sum_le_sum fun y _ => ?_
  rw [←mul_prod_erase _ (W y) (mem_univ a)]
  exact mul_le_mul_of_nonneg_left (prod_le_prod (fun i _ => w y i)
    (fun i e => other y i (mem_erase.mp e).1)) (w y a)

def chooseWord (k : Fin 3) (H : Fin n → Ticket → Prop) (S : Finset (Fin n))
    (c : Fin n → ℕ) (u : Fin n → Site → Site) (bs : Fin n → List Bool) (y : Site)
    (i : Fin n) := if i∈S then word k (H i) (c i) (u i y) (bs i) else H i

def fee (d c : ℕ) (bs : List Bool) := base d c / 2^bs.length

theorem tradeWords (k : Fin 3) (H : Fin n → Ticket → Prop) (S : Finset (Fin n))
    {a : Fin n} (ha : a∈S) (d : ℕ) (c j : Fin n → ℕ)
    (u : Fin n → Site → Site) (bs : Fin n → List Bool)
    (h : ∀ i∈S,Exposed k (d+j i) (H i))
    (hu : Function.Injective (u a)) (hf : j a ≤ 11)
    (hc : ∀ i∈S,d≤c i) (ht : ∀ i∈S,c i+(bs i).length≤46) :
    (∑ y, probability (history (chooseWord k H S c u bs y))) ≤
    probability (history H) * ((∏ i∈S,fee d (c i) (bs i)) * 2048 *
      ∏ i∈S.erase a,excess d (c i) (j i)) := by
  let m := fun i => if i∈S then fee d (c i) (bs i) *
      (if i=a then 2048 else excess d (c i) (j i)) else 1
  have eq : (∏ i,m i) = (∏ i∈S,fee d (c i) (bs i)) * 2048 *
      ∏ i∈S.erase a,excess d (c i) (j i) := by
    unfold m
    rw [←prod_filter,show univ.filter (fun i => i∈S)=S by ext;simp,
      prod_mul_distrib,mul_assoc,←mul_prod_erase S
      (fun i => if i=a then (2048:ℚ) else excess d (c i) (j i)) ha,if_pos rfl]
    congr 2
    exact prod_congr rfl fun i e => if_neg (mem_erase.mp e).1
  simp_rw [historyProb,←eq]
  refine trade a _ _ m (fun _ => probNN _) (fun _ _ => probNN _) ?_ ?_ ?_
  · intro i
    unfold m fee base excess
    split_ifs <;> positivity
  · simp only [chooseWord,ha,if_true,m,fee]
    have z := averaged (c:=c a) (h a ha) (u a) hu (bs a) (ht a ha)
    rw [←sum_mul] at z
    rw [div_mul_eq_mul_div,←mul_div_assoc,le_div_iff₀ (by positivity)]
    refine z.trans (mul_le_mul_of_nonneg_left ?_ (probNN _))
    rw [mul_comm]
    exact recovered (hc a ha) _ hf
  · intro y i ne
    by_cases e : i∈S
    · simp only [chooseWord,m,e,if_true,if_neg ne,fee]
      rw [div_mul_eq_mul_div,←mul_div_assoc,le_div_iff₀ (by positivity),←splitFactor (hc i e)]
      exact eachWord (h i e) _ _ (ht i e)
    simp [chooseWord,m,e]

#print axioms tradeWords
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
