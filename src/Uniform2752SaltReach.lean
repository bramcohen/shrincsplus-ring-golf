import Uniform2752SaltBias
import Uniform2752SaltQuote
import Alias29PortShape
import Alias29PortDisc

/-! Adaptation of the 2,753 `SaltMachineNewReach`.  Built in isolation before landing.
`Top.label` (not on main) becomes an explicit residue family `res : ∀ b, Node → Fin (2^b)` with
hypotheses; `stop` of `Uniform2754ChainServiceNewStopped` is copied as `stopRes`. -/
namespace Uniform2752.Salt
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp Finset BigOperators
open Alias29.Shortage (Ans Node merkleNodeOf bal_rsd rsd)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 5600

section stopdef
variable {N V : Type} [Fintype N] [DecidableEq N] [Fintype V] [DecidableEq V]
  (π : V → N) (res : ∀ b, N → Fin (2 ^ b))
def stopRes (b C T : ℕ) (h : Fin C ⊕ Fin C → V) :=
  tauH (eqr (res b)) (List.ofFn fun i => π (h (Sum.inl i)))
    (List.ofFn fun i => π (h (Sum.inr i))) T
end stopdef

section generic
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
    (res : ∀ b, Node → Fin (2 ^ b))
    (hw : ∀ x y, w x = w y ↔ res b (merkleNodeOf x) = res b (merkleNodeOf y))
    (h : Tape C Ans) :
    stopRes merkleNodeOf res b C T h = reach (w ∘ h) T := by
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
  unfold stopRes reach left right
  rw [first,first,second,second,transfer,transfer same]
  congr 1
  funext x y
  apply Bool.eq_iff_iff.mpr
  simp only [eqr,same,Function.comp_apply,decide_eq_true_eq,hw]
end generic

/-- Power-of-two moduli (all 2,752 moduli of `Top.row` except 56): `res b = rsd b`. -/
theorem stopBits (res : ∀ b, Node → Fin (2 ^ b)) (b C T : ℕ) (hb : b ≤ 120)
    (hres : ∀ x, res b x = rsd b x) (G : ℕ → ℝ) :
    (𝔼 h : Tape C Ans, G (stopRes merkleNodeOf res b C T h)) =
      𝔼 u : Tape C (Fin (2^b)), G (reach u T) := by
  have h := realized (C := C) b T (fun x => rsd b (merkleNodeOf x)) res
    (fun x y => by simp [hres])
  simp_rw [h]
  exact ex_pull _ (bal_rsd hb) id Function.injective_id (fun u => G (reach u T))

/-- Modulus 56 (the join of `Uniform2752.Top.row 8`), with `res 6` the residue mod 56. -/
theorem stop56 (res : ∀ b, Node → Fin (2 ^ b))
    (hres : ∀ x y, res 6 x = res 6 y ↔ x.toNat % 56 = y.toNat % 56)
    (C T : ℕ) (n : C+C ≤ 1024) (G : ℕ → ℝ) (pos : ∀ x, 0 ≤ G x) :
    (𝔼 h : Tape C Ans, G (stopRes merkleNodeOf res 6 C T h)) ≤
      (1+1/2^96)*(𝔼 u : Tape C (Fin 56), G (reach u T)) := by
  have hw : ∀ x y : Ans, code 56 x = code 56 y ↔
      res 6 (merkleNodeOf x) = res 6 (merkleNodeOf y) := by
    intro x y
    rw [hres]
    exact Fin.ext_iff
  simp_rw [realized (C := C) 6 T (code 56) res hw]
  exact (compare56 (J := Fin C ⊕ Fin C) (by simpa using n)
    (fun u => G (reach u T)) (fun u => pos _)).2

theorem stop56_lower (res : ∀ b, Node → Fin (2 ^ b))
    (hres : ∀ x y, res 6 x = res 6 y ↔ x.toNat % 56 = y.toNat % 56)
    (C T : ℕ) (n : C+C ≤ 1024) (G : ℕ → ℝ) (pos : ∀ x, 0 ≤ G x) :
    (1-1/2^96)*(𝔼 u : Tape C (Fin 56), G (reach u T)) ≤
      (𝔼 h : Tape C Ans, G (stopRes merkleNodeOf res 6 C T h)) := by
  have hw : ∀ x y : Ans, code 56 x = code 56 y ↔
      res 6 (merkleNodeOf x) = res 6 (merkleNodeOf y) := by
    intro x y
    rw [hres]
    exact Fin.ext_iff
  simp_rw [realized (C := C) 6 T (code 56) res hw]
  exact (compare56 (J := Fin C ⊕ Fin C) (by simpa using n)
    (fun u => G (reach u T)) (fun u => pos _)).1

/-- At the 2,752 join of modulus 56 the child width is `(Top.row 8).child = 263`. -/
theorem stop56_row8 (res : ∀ b, Node → Fin (2 ^ b))
    (hres : ∀ x y, res 6 x = res 6 y ↔ x.toNat % 56 = y.toNat % 56)
    (C T : ℕ) (hC : C = (Uniform2752.Top.row 8).child) (G : ℕ → ℝ) (pos : ∀ x, 0 ≤ G x) :
    (𝔼 h : Tape C Ans, G (stopRes merkleNodeOf res 6 C T h)) ≤
      (1+1/2^96)*(𝔼 u : Tape C (Fin 56), G (reach u T)) :=
  stop56 res hres C T (by rw [hC, row8_child]; norm_num) G pos

#print axioms stop56
#print axioms stopBits
#print axioms stop56_lower
end
end Uniform2752.Salt
