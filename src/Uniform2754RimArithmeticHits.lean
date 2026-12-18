import Uniform2754RimArithmeticGuard
import Mathlib.Data.List.Nodup

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

theorem rank_ok {g : GuardRank} (hg : g ∈ guardRanks) :
    g.i ≤ 11 ∧ g.j ≤ 13 ∧ g.i+g.j ≤ 22 :=
  of_decide_eq_true (List.all_eq_true.mp rankSanity.2.1 g hg)

theorem center_hits {g q : GuardRank} (hg : g ∈ guardRanks) (hq : q ∈ guardRanks)
    {A B u v : ℕ} (ha : A ∈ turns) (hb : B ∈ turns) (hu : u ∈ turns) (hv : v ∈ turns) :
    hits g q A B v (u,1-u) = [true,true,true,true] ↔
      u = A ∧ q = g ∧ (v = B ∨ (g.j = 13 ∧ g.k = 0)) := by
  have h1 := rank_ok hg
  have h2 := rank_ok hq
  have hinj : q = g ↔ q.i = g.i ∧ q.j = g.j := by
    refine ⟨by rintro rfl; simp, fun ⟨hi,hj⟩ => ?_⟩
    exact List.inj_on_of_nodup_map rankSanity.2.2 hq hg (Prod.ext hi hj)
  rw [hinj]
  simp [turns] at ha hb hu hv
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;>
    rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;>
    simp [hits,GuardRank.k] <;> omega

theorem other_misses (g q : GuardRank) {A B u v : ℕ} (ha : A ∈ turns) (hb : B ∈ turns)
    (hu : u ∈ turns) (hv : v ∈ turns) (cut : Cut) {p : Cut} (hp : p ∈ positions cut u) :
    hits g q A B v p ≠ [true,true,true,true] := by
  have hm : p ∈ [(1025,1026-2*u),((2048+u)%2049,(2049-u)%2049),
      ((2050+u)%2049,(2051-u)%2049),(1024,1025-2*u),(1026,1027-2*u)] := by
    unfold positions at hp
    simp only [List.mem_append] at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rcases hp with (((h|h)|h)|h)|h <;>
      (simp at h; tauto)
  simp [turns] at ha hb hu hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl <;>
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;>
    rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;> simp [hits]

end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
