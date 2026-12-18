import Uniform2754ChainRimSeat
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Assignment Pool Pool.BidRow Signed
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000


variable {J : Type} [Fintype J] [DecidableEq J] {q d e r : ℕ}

theorem shift (v a z p : List J) (hq : p.length ≤ 1)
    (ha : a = [] ∨ a.length+z.length < d+e-r) (hz : z.length ≤ e)
    {f : J → Bool → ℚ} {K : J → ℚ × Cost} {costs : Vectors} {bill : ℚ}
    (start : ∀ j ∈ p,quoted 12 (f j) (K j))
    (idle : ∀ j ∈ v,quoted 256 (f j) (K j))
    (early : ∀ j ∈ a,quoted (earlyK q d e) (f j) (K j))
    (late : ∀ j ∈ z,quoted (lateK q d e) (f j) (K j))
    {L : List J} (perm : (((p++v)++a)++z).Perm L)
    (nd : L.Nodup) (all : ∀ j,j ∈ L)
    (ord : ((L.map K).map Prod.snd).Perm costs)
    (factor : ((L.map K).map Prod.fst).prod = bill) :
    Seat q d e r f costs bill := by
  refine ⟨K,p,v,a,z,?_⟩
  dsimp only
  exact ⟨perm.symm.nodup nd,fun j => perm.mem_iff.mpr (all j),hq,ha,hz,start,idle,early,late,
    ((perm.map K).map Prod.snd).trans ord,(((perm.map K).map Prod.fst).prod_eq).trans factor⟩

/-- A designated first late label goes to the front. If there are no
late labels, any early label will do. No anchor is needed in the empty case. -/
theorem byGroup (v a z : List J)
    (ha : a.length + z.length ≤ d+e-r) (hz : z.length ≤ e)
    {f : J → Bool → ℚ} {K : J → ℚ × Cost} {costs : Vectors} {bill : ℚ}
    (idle : ∀ j ∈ v,quoted 256 (f j) (K j))
    (early : ∀ j ∈ a,quoted (earlyK q d e) (f j) (K j))
    (late : ∀ j ∈ z.tail,quoted (lateK q d e) (f j) (K j))
    (start : ∀ j ∈ z.head?,quoted 12 (f j) (K j))
    (nd : ((v++a)++z).Nodup) (all : ∀ j,j ∈ ((v++a)++z))
    (ord : ((((v++a)++z).map K).map Prod.snd).Perm costs)
    (factor : ((((v++a)++z).map K).map Prod.fst).prod = bill) :
    Seat q d e r f costs bill := by
  cases z with
  | cons j z =>
    simp only [List.length_cons] at ha hz
    refine shift v a z [j] (by simp) (.inr (by omega)) (by omega) ?_ idle early late ?_ nd all ord factor
    · simpa using start
    simpa using (List.perm_middle (a:=j) (l₁:=v++a) (l₂:=z)).symm
  | nil =>
    cases a with
    | nil =>
      exact shift v [] [] [] (by simp) (.inl rfl) hz (by simp) idle early late
        (List.Perm.refl _) nd all ord factor
    | cons j a =>
      simp only [List.length_cons,List.length_nil] at ha
      refine shift v a [] [j] (by simp) (.inr (by simp;omega)) hz ?_ idle
        (fun i hi => early i (List.mem_cons_of_mem _ hi)) late ?_ nd all ord factor
      · intro i hi
        refine relaxed (early i (by simp at hi; simp [hi])) ?_
        unfold earlyK bigReserve
        split <;> omega
      simpa using (List.perm_middle (a:=j) (l₁:=v) (l₂:=a)).symm

#print axioms byGroup
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
