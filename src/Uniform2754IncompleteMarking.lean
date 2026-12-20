import Uniform2754IncompleteAnchor
import Uniform2754HighSourceOrbitFirstAdjoin
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 20000
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
variable {S : Finset (Fin n)} {a : Fin n} {x : Fin n → ℚ}


variable {θ : Fin n → ℚ}

/-- Separate the common late-cut factor from the per-role lag decay. -/
theorem splitMarker (d B i j : ℕ) :
    marker d (B+i) j = (2^j-1) / 2^(B-(d+11)) / 2^(i-((d+11)-B)) := by
  unfold marker
  rw [show B+i-(d+11) = B-(d+11)+(i-((d+11)-B)) by omega,pow_add]
  field_simp

theorem weightedPower (nn : ∀ i,0≤x i) (pos : ∀ i,0 < θ i) (T : Finset (Fin n))
    (mx : ∀ i∈T,x i / θ i ≤ x a / θ a) (out : a∉T) :
    (θ a * ∏ i∈T,x i)^(insert a T).card ≤
      (∏ i∈insert a T,θ i) * (∏ i∈insert a T,x i)^T.card := by
  have p : (∏ i∈T, x i * θ a) ≤ ∏ i∈T, x a * θ i :=
    prod_le_prod (fun i _ => mul_nonneg (nn i) (pos a).le)
      (fun i e => (div_le_div_iff₀ (pos i) (pos a)).mp (mx i e))
  rw [prod_mul_distrib, prod_mul_distrib,prod_const,prod_const] at p
  rw [prod_insert out,prod_insert out,card_insert_of_notMem out,pow_succ,mul_pow,mul_pow]
  have q := mul_le_mul_of_nonneg_right p
    (mul_nonneg (pos a).le (pow_nonneg (prod_nonneg (s:=T) fun i _ => nn i) T.card))
  convert q using 1 <;> first | rfl | ring

theorem weightedNoSingle (nn : ∀ i,0≤x i) (pos : ∀ i,0 < θ i) (small : θ a ≤ 1)
    (h : a∈S) (mx : ∀ i∈S,x i / θ i ≤ x a / θ a)
    (B : Finset (Fin n) → ℚ) (bnn : ∀ u∈pairs S,0 ≤ B u)
    (ok : ∀ u∈pairs S,(∏ i∈u,θ i) * (∏ i∈u,x i)^(u.card-1) ≤ B u ^ u.card) :
    θ a * (∏ i∈S.erase a,(1+x i)) ≤ 1 + ∑ u∈pairs S,B u := by
  let D := (S.erase a).powerset.erase ∅
  have prop (T : Finset (Fin n)) (e : T∈D) :
      a∉T ∧ T⊆S ∧ insert a T∈pairs S := by
    obtain ⟨q,m⟩ := mem_erase.mp e
    have l := mem_powerset.mp m
    have out : a∉T := fun p => notMem_erase a S (l p)
    have sub := l.trans (erase_subset a S)
    have pos := card_pos.mpr (nonempty_iff_ne_empty.mpr q)
    refine ⟨out,sub,mem_filter.mpr ⟨mem_powerset.mpr (insert_subset h sub),?_⟩⟩
    rw [card_insert_of_notMem out]
    omega
  have inj : Set.InjOn (fun T : Finset (Fin n) => insert a T) D := by
    intro T p U q e
    simpa only [erase_insert (prop T p).1,erase_insert (prop U q).1] using
      congrArg (fun A : Finset (Fin n) => A.erase a) e
  have sub : D.image (fun T => insert a T) ⊆ pairs S := by
    intro u p
    obtain ⟨T,q,rfl⟩ := mem_image.mp p
    exact (prop T q).2.2
  rw [prod_one_add,←add_sum_erase _ _ (show ∅∈(S.erase a).powerset by simp),prod_empty,mul_add,mul_one,mul_sum]
  refine add_le_add small (le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub
    (fun u p _ => bnn u p)))
  rw [sum_image inj]
  refine sum_le_sum fun T p => ?_
  obtain ⟨out,l,m⟩ := prop T p
  have z := weightedPower (a:=a) nn pos T (fun i q => mx i (l q)) out
  have v := ok _ m
  rw [show (insert a T).card-1=T.card by rw [card_insert_of_notMem out];omega] at v
  by_contra! bad
  have positive : (insert a T).card ≠ 0 := by simp
  exact (not_lt_of_ge (z.trans v)) (pow_lt_pow_left₀ bad (bnn _ m) positive)
theorem physicalMarked {k : Fin 3} {B : ℕ} (r : Bool) {A : Family n}
    {S : Finset (Fin n)} (v : Fin n → Role) (ne : S.Nonempty)
    (D : Fin n → Option Spot) (vis : ∀ i,Exposed k t (A i))
    (time : ∀ i,t+stamp D i≤46) (hj : ∀ i∈S, stamp D i≤9) (cut : t≤B)
    (endTime : ∀ i∈S,B+(v i).lag+(v i).bits.length≤46)
    {Q : Ticket → Prop} {w : ℕ} (e : Exposed k w Q) (early : w+11≤B)
    (bs : List Bool) (late : B+bs.length≤46)
    (W : Finset (Fin n) → ℚ) (wn : ∀ u∈pairs S,0 ≤ W u)
    (ok : ∀ u∈pairs S,(∏ i∈u,anchorDiscount t (B+(v i).lag)) *
      (∏ i∈u,marker t (B+(v i).lag) (stamp D i))^(u.card-1) ≤ W u ^ u.card) :
    avg (fun x => Masks.ind (Q x ∧ turns x B bs) *
      probability (joint k B r (held k f t g A D) S v ((Event.path k x).site B))) ≤
      probability Q / 2^bs.length *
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
  refine le_trans (physicalAnchor (f:=f) (g:=g) r v ha D vis time (hj a ha) cut endTime e early bs late) ?_
  apply mul_le_mul_of_nonneg_left _ (div_nonneg (probNN _) (by positivity))
  rw [mul_assoc _ (anchorDiscount _ _)]
  exact mul_le_mul_of_nonneg_left z (mul_nonneg (probNN _)
    (prod_nonneg fun i _ => by unfold fee base; positivity))

#print axioms physicalMarked
#print axioms weightedNoSingle
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
