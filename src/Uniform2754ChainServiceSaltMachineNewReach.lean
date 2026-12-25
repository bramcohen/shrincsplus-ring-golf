import Uniform2754ChainServiceSaltMachineNewBias
import Uniform2754ChainServiceNewStopped

namespace Uniform2753.Service.Fee.Couple
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp Finset BigOperators
open Alias29.Shortage (Ans merkleNodeOf bal_rsd rsd)
open scoped Classical
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 5600

variable {R N : Type}
theorem transfer (r : N → N → Bool) (f g : ℕ → N) (A B : List ℕ) (T : ℕ) :
    tauH r (A.map f) (B.map g) T = tauH (fun i j => r (f i) (g j)) A B T := by
  have gen : ∀ s, disc r (A.map f) (B.map g) s =
      (disc (fun i j => r (f i) (g j)) A B s).map (Prod.map f g) := by
    intro s
    induction s with
    | zero => rfl
    | succ s ih =>
      simp only [disc, List.map_append, ih]
      congr 1
      unfold newp
      split_ifs
      · rw [List.getElem?_map]
        cases A[s / 2]? with
        | none => rfl
        | some x => simp only [Option.map_some, Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil, ← List.map_take, List.filter_map, List.map_map]; rfl
      · rw [List.getElem?_map]
        cases B[s / 2]? with
        | none => rfl
        | some x => simp only [Option.map_some, Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil, ← List.map_take, List.filter_map, List.map_map]; rfl
  simp only [tauH,List.length_map,gen]

theorem realized [DecidableEq R] [Nonempty R] {C : ℕ} (b T : ℕ) (w : Ans → R)
    (hw : ∀ x y, w x = w y ↔ Top.label b (merkleNodeOf x) = Top.label b (merkleNodeOf y))
    (h : Tape C Ans) :
    stop merkleNodeOf Top.label b C T h = reach (w ∘ h) T := by
  have first (i : Fin C → Fin C ⊕ Fin C) :
      (List.ofFn fun j => merkleNodeOf (h (i j))) =
        (List.range C).map (merkleNodeOf ∘ row h i) := by
    apply List.ext_getElem (by simp)
    intro j hj _
    have lt : j < C := by simpa using hj
    simp [row,lt]
  have second (i : Fin C → Fin C ⊕ Fin C) :
      (List.range C).map (row (w ∘ h) i) = (List.range C).map (w ∘ row h i) := by
    refine List.map_congr_left fun j hj => ?_
    simp [row,mem_range.mp hj]
  unfold stop reach left right
  rw [first,first,second,second,transfer,transfer same]
  congr 1
  funext x y
  apply Bool.eq_iff_iff.mpr
  simp only [eqr,same,Function.comp_apply,decide_eq_true_eq,hw]

theorem stopBits (b C T : ℕ) (hb : b ≤ 120) (ne : b ≠ 6) (G : ℕ → ℝ) :
    (𝔼 h : Tape C Ans, G (stop merkleNodeOf Top.label b C T h)) =
      𝔼 u : Tape C (Fin (2^b)), G (reach u T) := by
  have h := realized (C:=C) b T (fun x => rsd b (merkleNodeOf x))
    (fun x y => by simp [Top.label,ne])
  simp_rw [h]
  exact ex_pull _ (bal_rsd hb) id Function.injective_id (fun u => G (reach u T))

theorem stop56 (C T : ℕ) (n : C+C ≤ 1024) (G : ℕ → ℝ) (pos : ∀ x, 0 ≤ G x) :
    (𝔼 h : Tape C Ans, G (stop merkleNodeOf Top.label 6 C T h)) ≤
      (1+1/2^96)*(𝔼 u : Tape C (Fin 56), G (reach u T)) := by
  simp_rw [realized 6 T code56 code56_eq]
  exact (compare56 (J:=Fin C ⊕ Fin C) (by simpa using n)
    (fun u => G (reach u T)) (fun u => pos _)).2

theorem stop56_lower (C T : ℕ) (n : C+C ≤ 1024) (G : ℕ → ℝ) (pos : ∀ x, 0 ≤ G x) :
    (1-1/2^96)*(𝔼 u : Tape C (Fin 56), G (reach u T)) ≤
      (𝔼 h : Tape C Ans, G (stop merkleNodeOf Top.label 6 C T h)) := by
  simp_rw [realized 6 T code56 code56_eq]
  exact (compare56 (J:=Fin C ⊕ Fin C) (by simpa using n)
    (fun u => G (reach u T)) (fun u => pos _)).1

#print axioms stop56
#print axioms stopBits
#print axioms stop56_lower
end
end Uniform2753.Service.Fee.Couple
