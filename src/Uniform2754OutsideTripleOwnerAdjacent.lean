import Uniform2754OutsideTripleOwnerGrant
import Uniform2754OutsideTripleOwnerVariable
import Uniform2754OutsideTripleOverlapSame
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Interior.Schedule
open Finset Contacts Batch Tensor Function Window
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 23000
variable {n t j : ℕ} {k : Fin 3} {r : Ticket} {W : Bucket n → ℚ}
variable (S : Schedule n)

def toll (t : ℕ) : ℚ := if ∀ i,t+1 ∉ S.times i then 1/512 else 1/512+grant n

theorem tollNN (t : ℕ) : 0 ≤ S.toll t := by
  unfold toll
  split
  · norm_num
  exact add_nonneg (by norm_num) (grantNN n)

theorem feeNN (t : ℕ) (i : Fin n) {b : ℕ} (hb : b≤1) : 0 ≤ S.fee t b i := by
  obtain ⟨lo,hi⟩ := S.interval t i
  unfold fee
  generalize S.span t i = u at *
  interval_cases u <;> interval_cases b <;> norm_num

theorem both (supported : S.Supported k r W) (ht : t≤26) (hn : n≤28)
    (M : List (Mark n)) (ok : ∀ m ∈ M, m.y ≤ 2^m.c ∧ m.u+m.c ≤ 43 ∧ t < m.u) :
    (∑ i,∑ l, ∑ a : Bucket n, if At k t r (0,0) (a i) ∧ At k t r (0,1) (a l)
      then weightedCost k r W M a else 0) ≤ S.toll t * ∑ a,weightedCost k r W M a := by
  let F := weightedCost k r W M
  have nn (a) : 0 ≤ F a := mul_nonneg (supported.nn a) (indNN _)
  unfold toll
  split
  · rename_i away
    exact S.feePair nn (fun b hb i => S.routeLocal ok supported hb ht i (away i)) hn
  rename_i meet
  push Not at meet
  obtain ⟨i,hi⟩ := meet
  have clean (l) (ne : l ≠ i) : t+1 ∉ S.times l := by
    intro e
    exact ne (card_le_one.mp (S.single (t+1)) l (mem_filter.mpr ⟨mem_univ _,e⟩)
      i (mem_filter.mpr ⟨mem_univ _,hi⟩))
  let p := fun l => if l = i then (0:ℚ) else S.fee t 0 l
  let q := fun l => if l = i then (1:ℚ) else S.fee t 1 l
  refine S.adjacent (p:=p) (q:=q) i nn
    (fun l => ite_nonneg le_rfl (S.feeNN t l (by decide : 0≤1)))
    (fun l => ite_nonneg zero_le_one (S.feeNN t l (by decide : 1≤1)))
    ?_ ?_ (if_pos rfl) (if_pos rfl) (fun _ h => if_neg h) (fun _ h => if_neg h) hn
  · intro l
    by_cases e : l=i
    · subst l
      intro a
      rw [show p i=0 from if_pos rfl,zero_mul]
      apply sum_nonpos
      intro x _
      split
      · rename_i hit
        have z : W (update a i x) = 0 := by
          by_contra nz
          have u := supported.seen _ nz i (t+1) hi
          have b := noSame (t:=t) (b:=0) (by decide) (by simpa only [update_self] using hit) u
          exact Nat.zero_ne_one b
        simp only [weightedCost,z,zero_mul,le_refl]
      exact le_rfl
    rw [show p l = _ from if_neg e]
    exact S.routeLocal ok supported (by decide) ht l (clean l e)
  intro l
  by_cases e : l=i
  · subst l
    intro a
    rw [show q i=1 from if_pos rfl,one_mul]
    apply sum_le_sum
    intro x _
    split
    · exact le_rfl
    exact nn _
  rw [show q l = _ from if_neg e]
  exact S.routeLocal ok supported (by decide) ht l (clean l e)

theorem scheduleBound (supported : S.Supported k r W) (T : List ℕ)
    (sorted : T.Pairwise (· > ·)) (pre : ∀ t∈T,t<j)
    (hj : j≤27) (hn : n≤28) (L : List (Mark n))
    (ok : ∀ m∈L, m.y ≤ 2^m.c ∧ m.u+m.c ≤ 43 ∧ ∀ t∈T, t < m.u) :
    mass (weightedCost k r W L) (fun a => deepAt j k n a r ∧ ∀ t∈T, repair t k n a r) ≤
      (T.map S.toll).prod * ∑ a, weightedCost k r W L a := by
  exact variableFee S.toll S.tollNN hj hn W supported.nn T
    (fun t ht => S.both supported (by have := pre t ht;omega) hn) sorted pre L ok

#print axioms scheduleBound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Interior.Schedule
