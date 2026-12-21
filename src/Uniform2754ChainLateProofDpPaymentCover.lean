import Uniform2754ChainLateProofDpPaths

/-! Finite covers can be assembled one operator sum at a time. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.CensusDp
open Finset
open scoped Classical
variable {D E I : Type} {R : D → E → Prop} {cost : E → ℚ}

def Pays (R : D → E → Prop) (cost : E → ℚ) (U : Finset D) (limit : ℚ) :=
  ∃ B : Finset E, (∀ e ∈ B, 0 ≤ cost e) ∧
    (∀ d ∈ U, ∃ e ∈ B, R d e) ∧ (∑ e ∈ B, cost e) ≤ limit

theorem Pays.mono {U T : Finset D} {u v : ℚ} (h : Pays R cost U u)
    (sub : T ⊆ U) (le : u ≤ v) : Pays R cost T v := by
  obtain ⟨B,nn,hit,sum⟩ := h
  exact ⟨B,nn,fun d hd => hit d (sub hd),sum.trans le⟩

theorem Pays.empty {v : ℚ} (hv : 0 ≤ v) : Pays R cost ∅ v :=
  ⟨∅,by simp,by simp,by simpa using hv⟩

theorem Pays.sum {U : Finset D} (S : Finset I) (sets : I → Finset D) (v : I → ℚ)
    (cover : ∀ d ∈ U, ∃ i ∈ S, d ∈ sets i)
    (bounds : ∀ i ∈ S, Pays R cost (sets i) (v i)) :
    Pays R cost U (∑ i ∈ S, v i) := by
  let B := fun i => if h : i ∈ S then (bounds i h).choose else ∅
  have ok (i : I) (hi : i ∈ S) :
      (∀ e ∈ B i, 0 ≤ cost e) ∧
      (∀ d ∈ sets i, ∃ e ∈ B i, R d e) ∧ (∑ e ∈ B i, cost e) ≤ v i := by
    simp only [B,dif_pos hi]
    exact (bounds i hi).choose_spec
  refine ⟨S.biUnion B,?_,?_,?_⟩
  · intro e he
    obtain ⟨i,m,h⟩ := mem_biUnion.mp he
    exact (ok i m).1 e h
  · intro d hd
    obtain ⟨i,m,h⟩ := cover d hd
    obtain ⟨e,mem,hit⟩ := (ok i m).2.1 d h
    exact ⟨e,mem_biUnion.mpr ⟨i,m,mem⟩,hit⟩
  · refine (sum_cover _ S B cost (fun _ => cost) (fun i m => (ok i m).1) ?_).trans
      (sum_le_sum fun i m => (ok i m).2.2)
    intro e he
    obtain ⟨i,m,h⟩ := mem_biUnion.mp he
    exact ⟨i,m,h,le_rfl⟩

theorem Pays.add {U T W : Finset D} {u v : ℚ} (a : Pays R cost T u)
    (b : Pays R cost W v) (cover : ∀ d ∈ U, d ∈ T ∨ d ∈ W) :
    Pays R cost U (u+v) := by
  have h := Pays.sum (U:=U) (R:=R) (cost:=cost) (univ : Finset Bool)
    (fun i => if i then T else W) (fun i => if i then u else v) (by
      intro d hd
      rcases cover d hd with m|m
      · exact ⟨true,mem_univ _,m⟩
      · exact ⟨false,mem_univ _,m⟩) (by
        intro i _
        cases i
        · exact b
        · exact a)
  simpa [show (univ : Finset Bool) = {true,false} by decide,add_comm] using h

#print axioms Pays.sum
#print axioms Pays.add
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.CensusDp
