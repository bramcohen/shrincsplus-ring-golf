import Uniform2754ChainLateProofSatReuse
import Uniform2754ChainLateProofSatPoolCost

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat.Jobs
open Finset Contacts Paths Batch
noncomputable section
set_option maxHeartbeats 1600000

theorem verified {J : Jobs} {S : Store} {u b n k g : ℕ} {i : Bool}
    (h : J.fixed S u b n i k g = true) :
    (J.common g).rep.i = i ∧ (J.common g).rep.w.k = k ∧ J.Group S u b n g := by
  simp only [fixed,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at h
  obtain ⟨⟨⟨rfl,rfl⟩,ok⟩,each⟩ := h
  exact ⟨rfl,rfl,ok,each⟩

theorem accepts {J : Jobs} {S : Store} {u b n k g : ℕ} {i : Bool} {I : Page} {tail : Tail}
    (hi : (J.common g).rep.i = i) (hk : (J.common g).rep.w.k = k)
    (ok : J.Group S u b n g)
    (z : J.bills S u b n I tail i k g = true) :
    J.Passed S u b n I tail g := by
  subst i k
  simp only [bills,List.all_eq_true,List.mem_range,decide_eq_true_eq] at z
  exact ⟨ok,z⟩

def Sweep (J : Jobs) (S : Store) (u b n : ℕ) (I : Page) (tail : Tail) (lo hi : ℕ) :=
  ∀ g, lo ≤ g → g < hi → J.Passed S u b n I tail g

theorem Sweep.join {J : Jobs} {S : Store} {u b n lo mid hi : ℕ} {I : Page} {tail : Tail}
    (a : J.Sweep S u b n I tail lo mid) (z : J.Sweep S u b n I tail mid hi) :
    J.Sweep S u b n I tail lo hi := by
  intro g hg h
  rcases lt_or_ge g mid with hl|hl
  · exact a g hg hl
  exact z g hl h

theorem viaPlan {J : Jobs} {S : Store} {u b n k lo len : ℕ} {i : Bool}
    {I : Page} {tail : Tail}
    (f : (List.range len).all (fun j => J.fixed S u b n i k (lo+j)) = true)
    (z : (List.range len).all (fun j => J.bills S u b n I tail i k (lo+j)) = true) :
    J.Sweep S u b n I tail lo (lo+len) := by
  intro g hg hl
  have hm : g-lo ∈ List.range len := List.mem_range.mpr (by omega)
  have a := List.all_eq_true.mp f _ hm
  have t := List.all_eq_true.mp z _ hm
  rw [Nat.add_sub_of_le hg] at a t
  exact passed a t

theorem viaReuse {J : Jobs} {S : Store} {u b n k lo len : ℕ} {i : Bool}
    {I : Page} {tail : Tail} {R : ChannelRows} {words : ℕ → ℕ} {data : ℕ}
    {u' b' bits : ℕ}
    (hb : b ≠ 0) (hu : num u b ≠ 0) (hb' : b' ≠ 0) (hu' : num u' b' ≠ 0) (pos : 0 < bits)
    (room : ∀ d ≤ min (n-k) (10-k), roomFor u' b' n bits (J.tables i k).bits d)
    (support : J.Support R i k (min (n-k) (10-k)))
    (f : (List.range len).all (fun j => J.fixed S u b n i k (lo+j)) = true)
    (z : (List.range len).all (fun j => (J.tune R words bits).bills
      (S.reprice data) u' b' n I tail i k (lo+j)) = true) :
    (J.tune R words bits).Sweep (S.reprice data) u' b' n I tail lo (lo+len) := by
  intro g hg hl
  have hm : g-lo ∈ List.range len := List.mem_range.mpr (by omega)
  have a := List.all_eq_true.mp f _ hm
  have t := List.all_eq_true.mp z _ hm
  rw [Nat.add_sub_of_le hg] at a t
  obtain ⟨hi,hk,ok⟩ := verified a
  have limit := ok.1.2.2.1
  rw [cut,if_neg hb] at limit
  refine accepts hi hk (reuse ok hb hu hb' hu' pos ?_ ?_ words data) t
  · have bound := ok.1.2.1
    unfold table
    simp only [hi,hk]
    exact room _ (by omega)
  intro d hd
  have bound := ok.1.2.1
  rw [hi,hk]
  exact support d (by omega)

#print axioms viaReuse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat.Jobs
