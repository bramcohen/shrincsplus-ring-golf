import Uniform2754HighSourceOrbitFirstJoint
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

/-- Here d is the common exposure date t+11, before the extra j pins. -/
def anchorDiscount (d c : ℕ) : ℚ := 1 / 2^(min 2 (11-(c-d)))

def marker (d c j : ℕ) : ℚ := (2^j-1) / 2^(c-(d+11))

theorem markerNN (d c j : ℕ) : 0 ≤ marker d c j :=
  div_nonneg (sub_nonneg.mpr (one_le_pow₀ (by norm_num))) (by positivity)

theorem markerBound (d c j : ℕ) : excess d c j ≤ 1 + marker d c j := by
  unfold excess marker
  by_cases e : j ≤ c-(d+11)
  · rw [Nat.sub_eq_zero_of_le e,pow_zero]
    exact le_add_of_nonneg_right (markerNN d c j)
  rw [←sub_le_iff_le_add',le_div_iff₀ (by positivity),sub_mul,one_mul,←pow_add,
    Nat.sub_add_cancel (by omega : c-(d+11) ≤ j)]
  exact sub_le_sub_left (one_le_pow₀ (by norm_num)) _

theorem anchorBound {d c j : ℕ} (h : d ≤ c) (hj : j ≤ 9) :
    (2:ℚ)^(d+j-c) ≤ 2048 * anchorDiscount d c * base d c := by
  unfold base anchorDiscount
  rw [mul_right_comm, mul_div_cancel₀ _ (by norm_num : (2048:ℚ)≠0),
    ←mul_div_assoc,mul_one,le_div_iff₀ (by positivity),←pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

/-- The anchor is chosen before the target origin is summed out. Each
helper has a single full word, including any later returns. -/
theorem anchorWords (k : Fin 3) (H : Fin n → Ticket → Prop) (S : Finset (Fin n))
    {a : Fin n} (ha : a∈S) (d : ℕ) (c j : Fin n → ℕ)
    (u : Fin n → Site → Site) (bs : Fin n → List Bool)
    (h : ∀ i∈S,Exposed k (d+j i) (H i))
    (hu : Function.Injective (u a)) (hf : j a ≤ 9)
    (hc : ∀ i∈S,d≤c i) (ht : ∀ i∈S,c i+(bs i).length≤46) :
    (∑ y, probability (history (chooseWord k H S c u bs y))) ≤
    probability (history H) * ((∏ i∈S,fee d (c i) (bs i)) * (2048 * anchorDiscount d (c a)) *
      ∏ i∈S.erase a,(1 + marker d (c i) (j i))) := by
  let m := fun i => if i∈S then fee d (c i) (bs i) *
      (if i=a then 2048 * anchorDiscount d (c a) else (1 + marker d (c i) (j i))) else 1
  have eq : (∏ i,m i) = (∏ i∈S,fee d (c i) (bs i)) * (2048 * anchorDiscount d (c a)) *
      ∏ i∈S.erase a,(1 + marker d (c i) (j i)) := by
    unfold m
    rw [←prod_filter,show univ.filter (fun i => i∈S)=S by ext;simp,
      prod_mul_distrib,mul_assoc,←mul_prod_erase S
      (fun i => if i=a then 2048 * anchorDiscount d (c a) else (1 + marker d (c i) (j i))) ha,if_pos rfl]
    congr 2
    exact prod_congr rfl fun i e => if_neg (mem_erase.mp e).1
  simp_rw [historyProb,←eq]
  refine trade a _ _ m (fun _ => probNN _) (fun _ _ => probNN _) ?_ ?_ ?_
  · intro i
    have hn := markerNN d (c i) (j i)
    unfold m fee base anchorDiscount
    split_ifs <;> positivity
  · simp only [chooseWord,ha,if_true,m,fee]
    have z := averaged (c:=c a) (h a ha) (u a) hu (bs a) (ht a ha)
    rw [←sum_mul] at z
    rw [div_mul_eq_mul_div,←mul_div_assoc,le_div_iff₀ (by positivity)]
    refine z.trans (mul_le_mul_of_nonneg_left ?_ (probNN _))
    rw [mul_comm]
    exact anchorBound (hc a ha) hf
  · intro y i ne
    by_cases e : i∈S
    · simp only [chooseWord,m,e,if_true,if_neg ne,fee]
      rw [div_mul_eq_mul_div,←mul_div_assoc,le_div_iff₀ (by positivity)]
      have bound := markerBound d (c i) (j i)
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left bound (by unfold base; positivity)) (probNN _))
      rw [←splitFactor (hc i e)]
      exact eachWord (h i e) _ _ (ht i e)
    simp [chooseWord,m,e]

theorem jointAnchor {k : Fin 3} {B : ℕ} (r : Bool) {A : Family n}
    {S : Finset (Fin n)} (v : Fin n → Role) {a : Fin n} (ha : a∈S) (j : Fin n → ℕ)
    (vis : ∀ i∈S,Exposed k (t+j i) (A i)) (hj : j a≤9) (cut : t≤B)
    (endTime : ∀ i∈S,B+(v i).lag+(v i).bits.length≤46) :
    (∑ y, probability (joint k B r A S v y))/2048 ≤
      probability (history A) * (∏ i∈S,fee t (B+(v i).lag) (v i).bits) *
      anchorDiscount t (B+(v a).lag) * ∏ i∈S.erase a,(1 + marker t (B+(v i).lag) (j i)) := by
  simp_rw [jointEq]
  rw [div_le_iff₀ (by norm_num : (0:ℚ)<2048)]
  refine le_trans (anchorWords k A S ha t (fun i => B+(v i).lag) j
    (fun i => landing r (v i).lag (v i).offset) (fun i => (v i).bits)
    vis (oneLanding _ _ _) hj (fun _ _ => by omega) endTime) ?_
  exact le_of_eq (by ring)

theorem physicalAnchor {k : Fin 3} {B : ℕ} (r : Bool) {A : Family n}
    {S : Finset (Fin n)} (v : Fin n → Role) {a : Fin n} (ha : a∈S)
    (D : Fin n → Option Spot) (vis : ∀ i,Exposed k t (A i))
    (time : ∀ i,t+stamp D i≤46) (hj : stamp D a≤9) (cut : t≤B)
    (endTime : ∀ i∈S,B+(v i).lag+(v i).bits.length≤46)
    {Q : Ticket → Prop} {w : ℕ} (e : Exposed k w Q) (early : w+11≤B)
    (bs : List Bool) (late : B+bs.length≤46) :
    avg (fun x => Masks.ind (Q x ∧ turns x B bs) *
      probability (joint k B r (held k f t g A D) S v ((Event.path k x).site B))) ≤
      probability Q / 2^bs.length *
      (probability (history (held k f t g A D)) * (∏ i∈S,fee t (B+(v i).lag) (v i).bits) *
      anchorDiscount t (B+(v a).lag) * ∏ i∈S.erase a,(1 + marker t (B+(v i).lag) (stamp D i))) := by
  exact (cutWord k B bs w e early late _ (fun _ => probNN _)).trans
    (mul_le_mul_of_nonneg_left (jointAnchor r v ha (stamp D)
      (fun i _ => freeze D vis time i) hj cut endTime) (div_nonneg (probNN _) (by positivity)))

#print axioms anchorWords
#print axioms jointAnchor
#print axioms physicalAnchor
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
