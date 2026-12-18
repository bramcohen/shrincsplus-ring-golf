import Uniform2754HighSourceOrbitFirstAverage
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

theorem powerBound (nn : ∀ i,0≤x i) (T : Finset (Fin n))
    (mx : ∀ i∈T,x i≤x a) (out : a∉T) :
    (∏ i∈T,x i)^(insert a T).card ≤ (∏ i∈insert a T,x i)^T.card := by
  have p : ∏ i∈T,x i ≤ x a ^ T.card := by
    rw [←prod_const]
    exact prod_le_prod (fun i _ => nn i) mx
  rw [prod_insert out,card_insert_of_notMem out,pow_succ,mul_pow,mul_comm (_^T.card)]
  exact mul_le_mul_of_nonneg_right p (pow_nonneg (prod_nonneg fun i _ => nn i) _)

def pairs (S : Finset (Fin n)) := S.powerset.filter (fun u => 2≤u.card)

theorem noSingle (nn : ∀ i,0≤x i) (h : a∈S) (mx : ∀ i∈S,x i≤x a)
    (B : Finset (Fin n) → ℚ) (bnn : ∀ u∈pairs S,0 ≤ B u)
    (ok : ∀ u∈pairs S,(∏ i∈u,x i)^(u.card-1) ≤ B u ^ u.card) :
    (∏ i∈S.erase a,(1+x i)) ≤ 1 + ∑ u∈pairs S,B u := by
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
  rw [prod_one_add,←add_sum_erase _ _ (show ∅∈(S.erase a).powerset by simp),prod_empty]
  refine add_le_add_right (le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub
    (fun u p _ => bnn u p))) _
  rw [sum_image inj]
  refine sum_le_sum fun T p => ?_
  obtain ⟨out,l,m⟩ := prop T p
  have z := powerBound (a:=a) nn T (fun i q => mx i (l q)) out
  have v := ok _ m
  rw [show (insert a T).card-1=T.card by rw [card_insert_of_notMem out];omega] at v
  by_contra! bad
  have positive : (insert a T).card ≠ 0 := by simp
  exact (not_lt_of_ge (z.trans v)) (pow_lt_pow_left₀ bad (bnn _ m) positive)
#print axioms noSingle
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
