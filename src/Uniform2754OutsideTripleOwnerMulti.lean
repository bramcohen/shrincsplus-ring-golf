import Uniform2754OutsideTripleOwnerTraffic
import Uniform2754OutsideTripleOwnerGroup
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Interior.Traffic
open Finset Contacts Batch Tensor Function Window
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 23000
variable {n t j : ℕ} {k : Fin 3} {r : Ticket} {W : Bucket n → ℚ}
variable (D : Traffic n)

def occupied (t : ℕ) := univ.filter fun i => (t+1 ∈ D.times i ∨ t+1 ∈ D.starts i) ∧ t+1 ∉ D.centers i
def toll (t : ℕ) : ℚ := 1/512 + (D.occupied t).card * Schedule.grant n

theorem tollNN (t : ℕ) : 0 ≤ D.toll t :=
  add_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg _) (Schedule.grantNN _))

theorem both (supported : D.Supported k r W) (ht : t≤26) (hn : n≤28)
    (M : List (Mark n)) (ok : ∀ m ∈ M, m.y ≤ 2^m.c ∧ m.u+m.c ≤ 43 ∧ t < m.u) :
    (∑ i,∑ l, ∑ a : Bucket n, if At k t r (0,0) (a i) ∧ At k t r (0,1) (a l)
      then weightedCost k r W M a else 0) ≤ D.toll t * ∑ a,weightedCost k r W M a := by
  let F := weightedCost k r W M
  have nn (a) : 0 ≤ F a := mul_nonneg (supported.nn a) (indNN _)
  have clean {b : ℕ} (hb : b ≤ 1) (i) (hi : i ∉ D.occupied t) :
      Repair.Local k t r F i (0,b) (D.toSchedule.fee t b i) := by
    by_cases center : t+1 ∈ D.centers i
    · intro a
      refine le_trans (b:=0) (sum_nonpos ?_)
        (mul_nonneg (D.toSchedule.feeNN t i hb) (sum_nonneg fun x _ => nn _))
      intro x _
      split
      · rename_i hit
        have z : W (update a i x) = 0 := by
          by_contra nz
          have occ := (supported.seen _ nz).center i _ center
          have v := centerEarlier (i:=i) (t:=t) hb le_rfl
            (by simpa only [update_self] using hit) occ
          omega
        simp only [F,weightedCost,z,zero_mul,le_refl]
      exact le_rfl
    apply D.routeLocal ok supported hb ht
    simpa [occupied,center] using hi
  by_cases h : (D.occupied t).Nonempty
  · obtain ⟨i,hi⟩ := h
    refine D.toSchedule.groupGrant (D.occupied t) i hi nn ?_ ?_ hn
    · intro l
      split
      · rename_i h
        intro a
        rw [zero_mul]
        apply sum_nonpos
        intro x _
        split
        · rename_i hit
          have z : W (update a l x) = 0 := by
            by_contra nz
            exact Nat.zero_ne_one (D.same (supported.seen _ nz) (b:=0) (by decide)
              (i:=l) (t:=t) (by simpa only [update_self] using hit) (mem_filter.mp h).2.1)
          simp only [weightedCost,z,zero_mul,le_refl]
        exact le_rfl
      rename_i h
      exact clean (by decide) l h
    intro l
    split
    · intro a
      rw [one_mul]
      apply sum_le_sum
      intro x _
      split
      · exact le_rfl
      exact nn _
    rename_i h
    exact clean (by decide) l h
  rw [toll,not_nonempty_iff_eq_empty.mp h,card_empty,Nat.cast_zero,zero_mul,add_zero]
  exact D.toSchedule.feePair nn
    (fun b hb i => clean hb i fun hi => h ⟨i,hi⟩) hn

theorem occupiedUsed {a : Bucket n} (live : D.Live k r a) (t : ℕ) :
    D.occupied t ⊆ univ.filter (Used (Event.tapes k a) (Event.path k r) (t+1)) := by
  intro i hi
  obtain ⟨_,e,c⟩ := mem_filter.mp hi
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  rcases e with v|v
  · exact (live.visit i _ v).resolve_right c
  exact (live.land i _ v).1

def factor (T : List ℕ) := (T.map D.toll).prod

theorem factorNN (T : List ℕ) : 0 ≤ D.factor T := by
  apply List.prod_nonneg
  intro x hx
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp hx
  exact D.tollNN t

theorem bound (supported : D.Supported k r W) (T : List ℕ)
    (sorted : T.Pairwise (· > ·)) (pre : ∀ t∈T,t<j)
    (hj : j≤27) (hn : n≤28) (L : List (Mark n))
    (ok : ∀ m∈L, m.y ≤ 2^m.c ∧ m.u+m.c ≤ 43 ∧ ∀ t∈T, t < m.u) :
    mass (weightedCost k r W L) (fun a => deepAt j k n a r ∧ ∀ t∈T, repair t k n a r) ≤
      D.factor T * ∑ a, weightedCost k r W L a := by
  exact variableFee D.toll D.tollNN hj hn W supported.nn T
    (fun t ht => D.both supported (by have := pre t ht;omega) hn) sorted pre L ok

#print axioms bound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Interior.Traffic
