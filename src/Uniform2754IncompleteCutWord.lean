import Uniform2754IncompleteProjection
import Uniform2754IncompleteMarking
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace Invoice
open _root_.Uniform2754.IncompleteRows _root_.Uniform2754.IncompletePhase
variable {k : Fin 3} {H : Ticket → Prop} (W : Windows)

theorem cutWordPin (b : Bucket n) (e : Exposed k t H) (lo : 4 ≤ n) (hi : n ≤ 28)
    {B : ℕ} (start : t < B) (stop : B ≤ 44) (y : Site)
    (bs : List Bool) (late : B+bs.length ≤ 46) :
    atPin k (fun x => passed k b H t B x ∧ turns x B bs) B y ≤
      probability H * value (projection W n B t) / 2^bs.length / 2049 := by
  obtain ⟨j,hj,eq⟩ := minimum (probe W n) t (B-1-t) (fun h => (1,min 11 h))
  rw [projection,product,eq,product]
  have z := eachWord (c:=B) (passedExposed b e (show t ≤ t+j by omega) (by omega)) y bs late
  unfold multiplier at z
  rw [Nat.sub_eq_zero_of_le (by omega : t+j ≤ B),pow_zero] at z
  have w := z.trans (mul_le_mul_of_nonneg_right (reachBound W b e lo hi j (by omega)) (by positivity))
  rw [le_div_iff₀ (by norm_num : (0:ℚ)<2049),le_div_iff₀ (by positivity),mul_right_comm]
  refine le_trans (mul_le_mul_of_nonneg_right (le_trans (mul_le_mul_of_nonneg_right
    (probMono ?_) (by positivity)) w) (by norm_num)) ?_
  · intro x hx
    rw [readWord]
    exact ⟨⟨hx.1.1.1,fun u l r => hx.1.1.2 u l (by omega)⟩,hx.2,hx.1.2⟩
  rw [show B-1-t-j+1=B-(t+j) by omega]
  simp only [value,pow_zero,div_one,Nat.cast_one,Nat.cast_ofNat]
  exact le_of_eq (by ring)

/-- The helpers used in the probes are the same helpers tested by P.
The target point is bounded for each bucket before taking any helper average. -/
theorem transfer (e : Exposed k t H) (lo : 4 ≤ n) (hi : n ≤ 28)
    {B : ℕ} (start : t < B) (stop : B ≤ 44)
    (bs : List Bool) (late : B+bs.length ≤ 46) (P : Site → Bucket n → Prop) :
    probability (fun z : Bucket n × Ticket =>
      (passed k z.1 H t B z.2 ∧ turns z.2 B bs) ∧ P ((Event.path k z.2).site B) z.1) ≤
      probability H * value (projection W n B t) / 2^bs.length * ((∑ y, probability (P y))/2049) := by
  have scale (a b : ℚ) : a * (b/2049) = a/2049*b := by ring
  rw [probability,avgProd,scale]
  simp only [probability]
  rw [← Return.avgSeries,← avgTimes]
  apply avgMono
  intro b
  have eq (x : Ticket) : Masks.ind ((passed k b H t B x ∧ turns x B bs) ∧
      P ((Event.path k x).site B) b) = Masks.ind (passed k b H t B x ∧ turns x B bs) *
        Masks.ind (P ((Event.path k x).site B) b) := by
    unfold Masks.ind
    split_ifs <;> first | rfl | norm_num
    all_goals tauto
  simp_rw [eq]
  rw [cutSum k _ B (fun y => Masks.ind (P y b)),mul_sum]
  exact sum_le_sum fun y _ => mul_le_mul_of_nonneg_right
    (cutWordPin W b e lo hi start stop y bs late) (by unfold Masks.ind; split <;> norm_num)

#print axioms transfer
end Invoice

theorem projectedMarked (P : _root_.Uniform2754.IncompleteRows.Windows) {k : Fin 3} {B : ℕ} (r : Bool) {A : Family n}
    {S : Finset (Fin n)} (v : Fin n → Role) (ne : S.Nonempty)
    (D : Fin n → Option Spot) (vis : ∀ i,Exposed k t (A i))
    (time : ∀ i,t+stamp D i≤46) (hj : ∀ i∈S, stamp D i≤9) (cut : t≤B)
    (endTime : ∀ i∈S,B+(v i).lag+(v i).bits.length≤46)
    {Q : Ticket → Prop} {w : ℕ} (e : Exposed k w Q) (early : w < B)
    (lo : 4 ≤ n) (hi : n ≤ 28) (stop : B ≤ 44)
    (bs : List Bool) (late : B+bs.length≤46)
    (W : Finset (Fin n) → ℚ) (wn : ∀ u∈pairs S,0 ≤ W u)
    (ok : ∀ u∈pairs S,(∏ i∈u,anchorDiscount t (B+(v i).lag)) *
      (∏ i∈u,marker t (B+(v i).lag) (stamp D i))^(u.card-1) ≤ W u ^ u.card) :
    probability (fun z : Bucket n × Ticket =>
      (passed k z.1 Q w B z.2 ∧ turns z.2 B bs) ∧
        joint k B r (held k f t g A D) S v ((Event.path k z.2).site B) z.1) ≤
      probability Q * Invoice.value (_root_.Uniform2754.IncompleteRows.projection P n B w) / 2^bs.length *
      (probability (history (held k f t g A D)) * (∏ i∈S,fee t (B+(v i).lag) (v i).bits) *
      (1 + ∑ u∈pairs S,W u)) := by
  let X := fun i => marker t (B+(v i).lag) (stamp D i)
  let R := fun i => anchorDiscount t (B+(v i).lag)
  obtain ⟨a,ha,mx⟩ := exists_max_image S (fun i => X i / R i) ne
  have pos (i) : 0 < R i := by unfold R anchorDiscount; positivity
  have small : R a ≤ 1 := by
    unfold R anchorDiscount
    exact div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)
  have z := weightedNoSingle (x:=X) (fun i => markerNN _ _ _) pos small ha mx W wn ok
  let J := joint k B r (held k f t g A D) S v
  refine (Invoice.transfer P e lo hi early stop bs late J).trans ?_
  apply mul_le_mul_of_nonneg_left _ (div_nonneg
    (mul_nonneg (probNN _) (by unfold Invoice.value; positivity)) (by positivity))
  have non : 0 ≤ ∑ y, probability (J y) := sum_nonneg fun _ _ => probNN _
  refine le_trans (div_le_div_of_nonneg_left non (by norm_num : (0:ℚ)<2048)
    (by norm_num : (2048:ℚ)≤2049)) ?_
  refine (jointAnchor (A:=held k f t g A D) r v ha (stamp D)
    (fun i _ => freeze D vis time i) (hj a ha) cut endTime).trans ?_
  rw [mul_assoc _ (anchorDiscount _ _)]
  exact mul_le_mul_of_nonneg_left z (mul_nonneg (probNN _)
    (prod_nonneg fun i _ => by unfold fee base; positivity))

#print axioms projectedMarked
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
