import Uniform2752InteriorBandPaidLeaf
import Uniform2752InteriorBandPick
import Uniform2752InteriorBandResolve

namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Words
open Finset Uniform2752InteriorBandTariff
open scoped Classical
set_option autoImplicit false

set_option maxHeartbeats 1200000

section
variable {X : Type} (w : X → ℕ) (K : Consts) (q : ℕ)
  (c : Finset X → ℚ) (U : Finset X)

def levels (f r : ℕ) := (f = 0 ∧ r = 32) ∨ (f = 1 ∧ r = 64) ∨ (f = 2 ∧ r = 128)

theorem paid_split (hu : 0 < K.weight) (c0 : ∀ m ⊆ U, 0 ≤ c m)
    (pool : ∀ x ∈ U, w x ∈ [1,2,4,8,16,32] ∨ w x = 64 ∨ w x = 128)
    (fits : ∀ b, (U.filter fun y => w y = b).card ≤ W b)
    (f r : ℕ) (lev : levels f r)
    (B S : Finset X) (sep : Disjoint S B) (sub : B ∪ S ⊆ U)
    (Ks : List ℕ) (rep : represents w B Ks) (len : Ks.length = B.card) (size : B.card ≤ 4)
    (left : ℕ) (enough : left ≤ ∑ x ∈ S, w x ∨ B.card = 4)
    (bound : ∀ x ∈ S, w x ≤ r)
    (paid : Paid w K c U (fun T => Uniform2752InteriorBandTariff.split K q (f+1) T Ks left r)) :
    1 ≤ ∑ m ∈ U.powerset, c m := by
  induction f generalizing r B S Ks left
  all_goals
    have bu : B ⊆ U := subset_union_left.trans sub
    have su : S ⊆ U := subset_union_right.trans sub
    by_cases stop : left = 0 ∨ Ks.length = 4
    · have p := paid B bu size Ks K.weight rep (fun T => by
        dsimp only
        rw [Uniform2752InteriorBandTariff.split,if_pos stop]
        simp [tset])
      rw [div_self (by positivity)] at p
      exact p.trans (single_le_sum (f := c) (fun m hm => c0 m (mem_powerset.mp hm))
        (mem_powerset.mpr bu))
    have h := enough.resolve_right (by omega)
    unfold levels at lev
  · have small : r < 64 := by omega
    refine paid_leaf w K q c U hu c0 B S sep sub Ks rep len size left (by omega) h ?_
      (fun b => (card_le_card (filter_subset_filter _ su)).trans (fits b)) ?_
    · intro x hx
      have p := pool x (su hx)
      have a := bound x hx
      exact p.resolve_right (by omega)
    intro m hm sz J v hj emit
    apply paid m hm sz J v hj
    intro T
    dsimp only
    rw [Uniform2752InteriorBandTariff.split,if_neg stop,if_pos small]
    exact emit T
  · rename_i f ih
    have large : 64 ≤ r := by omega
    obtain ⟨D,ds,room,early,done⟩ := pick_class S w left r (4 - Ks.length) h
    let R := S.filter fun x => w x ≠ r
    have ds' : D ⊆ S := ds.trans (filter_subset _ _)
    have fresh := sep.mono_left ds'
    have card : (D ∪ B).card = D.card + B.card := card_union_of_disjoint fresh
    have next : levels f (r/2) := by unfold levels; omega
    have rs : R ⊆ S := filter_subset _ _
    have outside : Disjoint R (D ∪ B) := by
      rw [disjoint_union_right]
      exact ⟨disjoint_left.mpr fun x hx hd => (mem_filter.mp hx).2 (mem_filter.mp (ds hd)).2,
        sep.mono_left rs⟩
    have sub' := union_subset (union_subset (ds'.trans su) bu) (rs.trans su)
    have hd := same_class w D (r := r) (fun x hx => (mem_filter.mp (ds hx)).2)
    refine ih _ next _ _ outside sub' _ (combine w D hd rep fresh)
      (by rw [List.length_append,List.length_replicate,len,card]) (by omega)
      (left - D.card*r) ?_ ?_ ?_
    · rcases done with hit|full|rest
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
      exact Or.inl rest
    · intro x hx
      obtain ⟨xs,ne⟩ := mem_filter.mp hx
      change w x ≠ r at ne
      have a := bound x xs
      have p := pool x (su xs)
      simp at p
      rcases p with h|h|h
      · rcases h with h|h|h|h|h|h <;> omega
      · omega
      · omega
    intro m hm sz J v hj emit
    have limit := (card_le_card ds).trans
      ((card_le_card (filter_subset_filter (fun y => w y = r) su)).trans (fits r))
    exact paid m hm sz J v hj fun T => Loop.follow K q _ T Ks left r D.card
      (not_or.mp stop).1 (not_or.mp stop).2 large (le_min limit room) early emit
end

def raw (K : Consts) (q left : ℕ) := Uniform2752InteriorBandTariff.split K q 3 [] [] left 128

def complete (K : Consts) (q left : ℕ) : Bool :=
  (polynomial K q left).length == (raw K q left).length

theorem polynomial_cover {X : Type} (w : X → ℕ) (K : Consts) (q left : ℕ)
    (c : Finset X → ℚ) (U : Finset X)
    (hu : 0 < K.weight) (c0 : ∀ m ⊆ U, 0 ≤ c m)
    (pool : ∀ x ∈ U, w x ∈ [1,2,4,8,16,32] ∨ w x = 64 ∨ w x = 128)
    (fits : ∀ b, (U.filter fun y => w y = b).card ≤ W b)
    (enough : left ≤ ∑ x ∈ U, w x)
    (check : complete K q left = true)
    (pay : ∀ m ⊆ U, m.card ≤ 4 → ∀ J v, represents w m J →
      (J,v) ∈ polynomial K q left → (v : ℚ) / K.weight ≤ c m) :
    1 ≤ ∑ m ∈ U.powerset, c m := by
  have perm : (polynomial K q left).Perm (raw K q left) :=
    Loop.resolve_perm _ (beq_iff_eq.mp check)
  refine paid_split w K q c U hu c0 pool fits 2 128 (by unfold levels; simp)
    ∅ U (by simp) (by simp) [] (by simp [represents]) rfl (by simp)
    left (Or.inl enough) ?_ ?_
  · intro x hx
    have p := pool x hx
    simp at p
    omega
  intro m sub size J v rep emit
  exact pay m sub size J v rep (perm.mem_iff.mpr (emit []))

end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Words
