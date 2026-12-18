import Uniform2754ChainLateProofTableBill
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

open Reentry.Paired Reentry.Paired.Forest Paths

def localOK (k : Fin 3) (x : Ticket) (y : Bucket n) (j : ℕ) (r : Fin n → ℕ)
    (b : Fin 11) (u : Bool) (d : Mask) :=
  (∀ i ∈ d, 4*b.val+i.val < j) ∧
  (∀ i : Fin 4, 4*b.val+i.val < j → i ∉ d →
    ∃ l, 4*b.val+i.val < r l ∧ ∃ bit,
      directObservation (Event.path k x) (Event.path k (y l)) (4*b.val+i.val) bit) ∧
  (∀ i ∈ d, ∀ l, 4*b.val+i.val < r l →
    (Event.path k (y l)).site (4*b.val+i.val+1) ≠ Sibling (Event.path k x) (4*b.val+i.val)) ∧
  (needMask u d).card * 2 ≤ (univ.filter (fun i => 4*b.val < r i)).card ∧
  Duties (Event.path k x) (4*b.val) (needMask u d) (fun l => Event.path k (y l))

theorem edgeLocal {y : Bucket n} {r : Fin n → ℕ} {b : Fin 11} {u : Bool} {d : Mask}
    (h : d ∈ edges k x y j r b u) : localOK k x y j r b u d := by
  obtain ⟨a,m,rfl⟩ := mem_image.mp h
  obtain ⟨_,g,rfl⟩ := mem_filter.mp m
  refine ⟨?_,?_,?_,pairCount g b,?_⟩
  · intro i hi
    obtain ⟨ht,_⟩ := (mem_filter.mp hi).2
    exact ht
  · intro i hi neg
    let t : Fin j := ⟨4*b.val+i.val,hi⟩
    have ok := g.2.1 t
    cases e : a t with
    | inl p =>
      obtain ⟨l,bit⟩ := p
      rw [e,geometry] at ok
      have f := (anchorSpec a l).2.1 _ (Logged.single t bit e)
      exact ⟨l,f.trans (g.1 l).1,bit,ok⟩
    | inr p =>
      exact (neg (mem_filter.mpr ⟨mem_univ _,hi,p,e⟩)).elim
  · intro i hi l live
    obtain ⟨ht,p,e⟩ := (mem_filter.mp hi).2
    exact g.2.2 ⟨_,ht⟩ ⟨p,e⟩ l live
  · intro i hi
    obtain ⟨t,eq,_⟩ := previousPair a b i hi
    refine ⟨by omega,fun o => ?_⟩
    obtain ⟨l,_,site⟩ := livePair g b i hi o
    exact ⟨l,site⟩

def localEdges (k : Fin 3) (x : Ticket) (y : Bucket n) (j : ℕ) (r : Fin n → ℕ)
    (b : Fin 11) (u : Bool) :=
  univ.filter (localOK k x y j r b u)

theorem localTransfer (k : Fin 3) (x : Ticket) (y : Bucket n) (j : ℕ) (r : Fin n → ℕ)
    (q : Fin 11 → Fin n → Choice) (V : ℕ → Bool → ℚ) (last : ∀ u, 1 ≤ V 11 u)
    (nn : ∀ t u, 0 ≤ V t u)
    (step : ∀ (b : Fin 11) u,
      ∑ d ∈ localEdges k x y j r b u, oneSlotCost j q b d *
        V (b.val+1) (Reentry.Paired.pending d) ≤ V b.val u) :
    jointPrice k x y j r q ≤ V 0 false := by
  apply twoState k x y j r q V last
  intro b u
  refine le_trans ?_ (step b u)
  exact sum_le_sum_of_subset_of_nonneg
    (fun d hd => mem_filter.mpr ⟨mem_univ _,edgeLocal hd⟩)
    (fun d _ _ => mul_nonneg (slotNN _ _ _ _) (nn _ _))
#print axioms localTransfer
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
