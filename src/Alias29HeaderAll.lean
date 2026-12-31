import Alias29HeaderPatternSum
import Alias29HeaderTickets
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
namespace Alias29.Header.Price
open Finset
noncomputable section
variable {q u z : ℕ} {Ω : Type} [Fintype Ω] [DecidableEq Ω] {s : Stream q} {d : Draw Ω}
attribute [local irreducible] alive hit expU price tilt rates ticket
set_option maxHeartbeats 1000000

private theorem compress (F : Finset ℕ) (f : ℕ → ℝ) :
    (∑ x ∈ F.powerset, f x.card) = ∑ j ∈ range (F.card+1), (F.card.choose j:ℝ)*f j := by
  rw [sum_powerset]
  apply sum_congr rfl
  intro j _
  rw [sum_powersetCard,nsmul_eq_mul]

private theorem sum2 (f : ℕ → ℕ → ℕ) (m n : ℕ) :
    (∑ i ∈ range m, ∑ j ∈ range n, f i j) =
    ((List.range m).flatMap fun i => (List.range n).map (fun j => f i j)).sum := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ,List.range_succ,List.flatMap_append,List.sum_append,ih]
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
    congr 1

def chargeRow (q : ℕ) (a : ℕ → ℕ → ℕ) (h e : ℕ) :=
    Nat.choose 15 h * Nat.choose 2 e * q.descFactorial (h+e) *
      price q 64 h e (a h e) * 2048^(17-h-e)

theorem rowBound (q : ℕ) (a : ℕ → ℕ → ℕ) :
    (∑ F ∈ mid.powerset, ∑ G ∈ edge.powerset,
      perPattern q 64 F.card G.card (a F.card G.card)) ≤ (row q a:ℝ)/2^200 := by
  have hr : ∀ h, (∑ G ∈ edge.powerset, perPattern q 64 h G.card (a h G.card)) =
      ∑ e ∈ range 3, (Nat.choose 2 e:ℝ)*perPattern q 64 h e (a h e) := by
    intro h
    have he := compress edge (fun e => perPattern q 64 h e (a h e))
    rw [show edge.card=2 by decide] at he
    exact he
  simp_rw [hr]
  have hc := compress mid (fun h => ∑ e ∈ range 3, (Nat.choose 2 e:ℝ)*perPattern q 64 h e (a h e))
  rw [show mid.card=15 by decide] at hc
  rw [hc]
  have u := ceilReal (x:=∑ h ∈ range 16, ∑ e ∈ range 3, chargeRow q a h e)
    (y:=2048^17) (by decide)
  have he : row q a = divUp (∑ h ∈ range 16, ∑ e ∈ range 3, chargeRow q a h e) (2048^17) := by
    rw [sum2]; rfl
  rw [he]
  refine le_trans ?_ (div_le_div_of_nonneg_right u (by positivity))
  simp only [Nat.cast_sum,div_eq_mul_inv,sum_mul,mul_sum]
  apply sum_le_sum
  intro h hh
  apply sum_le_sum
  intro e he
  have h1 := mem_range.mp hh
  have h2 := mem_range.mp he
  rw [perPattern,chargeRow]
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  have hx : (2048:ℝ)^17 = 2048^(17-h-e) * 2048^(h+e) := by
    rw [← pow_add,show 17-h-e+(h+e)=17 by omega]
  rw [hx,div_pow,one_pow]
  exact le_of_eq (by field_simp)

theorem wide (hq : 0 < q) (hq' : q ≤ 78) (z : ℕ) (d : Draw Ω) (hp : ∀ i, 0 ≤ d.p i)
    (S : Finset (Fin q → Ω)) (hs : ∀ v ∈ S, ∃ s, realized 64 z d s v)
    (a : ℕ → ℕ → ℕ) :
    (∑ v ∈ S, iid d.p v) ≤ (row q a:ℝ)/2^200 := by
  classical
  let P := piece 64 z d S
  have e : S = mid.powerset.biUnion (fun F => edge.powerset.biUnion (P F)) := by
    ext v
    constructor
    · intro hv
      obtain ⟨s,h⟩ := hs v hv
      exact mem_biUnion.mpr ⟨midSet s,mem_powerset.mpr (mid_mem s),
        mem_biUnion.mpr ⟨edgeSet s,mem_powerset.mpr (edge_mem s),
          mem_filter.mpr ⟨hv,s,h,rfl,rfl⟩⟩⟩
    · intro h
      obtain ⟨_,_,h⟩ := mem_biUnion.mp h
      obtain ⟨_,_,h⟩ := mem_biUnion.mp h
      exact (mem_filter.mp h).1
  have hn : ∀ v : Fin q → Ω, 0 ≤ iid d.p v := fun _ => prod_nonneg (fun _ _ => hp _)
  rw [e]
  refine (covering _ _ _ hn).trans (le_trans ?_ (rowBound q a))
  apply sum_le_sum
  intro F _
  refine (covering _ _ _ hn).trans (sum_le_sum ?_)
  intro G _
  exact piece_bound hq hq' (by decide) (by decide) (by decide) z d S F G _

theorem narrow (hq : 0 < q) (hq' : q ≤ 78) (z : ℕ) (d : Draw Ω) (hp : ∀ i, 0 ≤ d.p i)
    (hu : u ≤ 32) (hu1 : 0 < u) (hu2 : u ∣ R)
    (S : Finset (Fin q → Ω)) (hs : ∀ v ∈ S, ∃ s, realized u z d s v) (a : ℕ) :
    (∑ v ∈ S, iid d.p v) ≤ (price q u 0 0 a:ℝ)/2^200 := by
  classical
  have e : S ⊆ piece u z d S ∅ ∅ := by
    intro v hv
    obtain ⟨s,h⟩ := hs v hv
    have em : witnessKeys s = ∅ := by
      apply eq_empty_of_forall_notMem
      intro i hi
      obtain ⟨a,b⟩ := mem_filter.mp hi
      exact no_key s h.1 4 i (by have := mem_range.mp a; omega) (show 16*(2*u) ≤ 1024 by omega) b
    exact mem_filter.mpr ⟨hv,s,h,by simp [midSet,em],by simp [edgeSet,em]⟩
  have h := piece_bound hq hq' (by omega) hu1 hu2 z d S ∅ ∅ a
  simp only [perPattern,card_empty,add_zero,Nat.descFactorial_zero,Nat.cast_one,pow_zero,one_mul] at h
  exact (sum_le_sum_of_subset_of_nonneg e (fun _ _ _ => prod_nonneg (fun _ _ => hp _))).trans h

theorem high_prob (d : Draw Ω) (hp : ∀ i, 0 ≤ d.p i)
    (S : Finset (Fin q → Ω)) (hs : ∀ v ∈ S, ∃ s, realized u z d s v) (hu : 0 < u) :
    (∑ v ∈ S, iid d.p v) ≤ (avoid q u:ℝ)/2^200 := by
  by_cases h : S.Nonempty
  · let F := fun (_ : Fin q) (x : Ω) => if x ∈ d.ok then (1:ℝ) else 0
    have a := markov d.p hp S F (by intros;unfold F;split <;> norm_num) 1 (by
      intro v hv
      obtain ⟨_,_,_,_,_,_,_,ok,_⟩ := hs v hv
      simp [F,ok])
    obtain ⟨v,hv⟩ := h
    obtain ⟨_,_,_,law,_⟩ := hs v hv
    unfold F at a
    simp only [mul_one,ind,prod_const,card_univ,Fintype.card_fin] at a
    refine a.trans ((pow_le_pow_left₀ ?_ law.safe _).trans (avoid_upper q u hu))
    exact sum_nonneg (fun i _ => hp i)
  · rw [not_nonempty_iff_eq_empty.mp h,sum_empty]
    positivity

theorem header (k : Fin 3) (z : ℕ) (d : Draw Ω) (hp : ∀ i, 0 ≤ d.p i)
    (S : Finset (Fin q → Ω)) (hs : ∀ v ∈ S, ∃ s, realized (16*2^k.val) z d s v)
    (hq : q ≤ 98) : (∑ v ∈ S, iid d.p v) ≤ (ticket q k:ℝ)/2^200 := by
  by_cases hlo : q < 16
  · have hem : S = ∅ := by
      apply eq_empty_of_forall_notMem
      intro v hv
      obtain ⟨s,hr,_,_,_,_,_,_,t,_⟩ := hs v hv
      have u := Nat.pow_le_pow_right (by decide : 0 < 2) (show k.val ≤ 2 by omega)
      exact impossible s t hr (by omega) (by omega)
    rw [hem,sum_empty]; positivity
  by_cases hhi : 78 < q
  · obtain ⟨j,hj⟩ : ∃ j : Fin 20, 79+j.val = q := ⟨⟨q-79,by omega⟩,by dsimp; omega⟩
    have h := high j k
    rw [hj] at h
    rw [h]
    exact high_prob d hp S hs (by positivity)
  have hv : ticket q k = (computed q).getD k 0 := by
    unfold ticket; rw [checks (by omega) (by omega)]
    rfl
  rw [hv]
  have l : 0 < q := by omega
  have u : q ≤ 78 := by omega
  rcases k with ⟨j,hk⟩
  interval_cases j
  · exact narrow l u z d hp (u:=16) (by decide) (by decide) (by decide) S hs (tilt q 0)
  · exact narrow l u z d hp (u:=32) (by decide) (by decide) (by decide) S hs (tilt q 1)
  · have lookup (x y z : ℕ) : [x,y,z].getD 2 0 = z := rfl
    unfold computed
    rw [lookup]
    exact wide l u z d hp S hs (fun h e => tilt q (2+3*h+e))
#print axioms header
end
end Alias29.Header.Price

-- rss41004
