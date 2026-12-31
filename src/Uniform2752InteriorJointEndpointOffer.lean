import Uniform2752InteriorJointOfferCarry
import Uniform2752InteriorJointAgeSupport

/-! JointEndpointOffer2752. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands.Dated
open Uniform2752InteriorBandValue Uniform2752InteriorBandTargets
set_option autoImplicit false
set_option maxHeartbeats 1400000

private theorem flagExists (c : Case) (a : Data) (b : ℕ) (h : ∃ x, x ∈ a.flags b) :
    ∃ fi, fi ∈ (matrixBlock c a b).flags := by
  obtain ⟨x,hx⟩ := h
  unfold matrixBlock Uniform2752InteriorBandMatrix.toBlock block
  exact ⟨_,List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨x,hx,rfl⟩,rfl⟩⟩

private theorem emitted (c : Case) (a : Data) (t d : ℕ)
    (low : c.2.2 < t) (high : t ≤ c.2.2 + (if c.1 then 2 else 6))
    (key : d = t-c.2.2 ∨ (d = t-c.2.2+6 ∧
      ∀ x ∈ a.flags (t/4), x.forced (t%4) ≠ none))
    (fi : FlagIn) (hf : fi ∈ (matrixBlock c a (t/4)).flags) :
    d ∈ fi.locals.map Prod.fst := by
  unfold matrixBlock Uniform2752InteriorBandMatrix.toBlock block at hf
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hf
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hf
  simp only [flagSrc,List.map_map,Function.comp_def]
  have e : d ∈ (emit c (t/4) x (t%4)).map Prod.fst := by
    unfold emit
    dsimp only
    rw [show 4*(t/4)+t%4 = t by omega,if_pos ⟨low,high⟩]
    rcases key with rfl | ⟨rfl,h⟩
    · exact List.mem_cons_self
    · cases eq : x.forced (t%4) with
      | none => exact (h x hx eq).elim
      | some op => simp
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp e
  exact List.mem_map.mpr ⟨z,List.mem_flatMap.mpr
    ⟨t%4,List.mem_range.mpr (by omega),hz⟩,rfl⟩

theorem dayOffer (k : Fin 3) (q : ℕ) (c : Case) (a : Data) (b t d : ℕ)
    (hb : c.2.2/4 ≤ b ∧ b ≤ t/4) (ht : t < 44)
    (active : ∀ i < 11, ∃ x, x ∈ a.flags i)
    (low : c.2.2 < t) (high : t ≤ c.2.2 + (if c.1 then 2 else 6))
    (key : d = t-c.2.2 ∨ (d = t-c.2.2+6 ∧
      ∀ x ∈ a.flags (t/4), x.forced (t%4) ≠ none))
    (fi : FlagIn) (hf : fi ∈ (matrixBlock c a b).flags) :
    d ∈ (alternatives (inputs k q c a) b fi).map Prod.fst := by
  apply (offers _ _ _ _).mpr
  right
  by_cases here : b = t/4
  · exact Or.inr (emitted c a t d low high key fi (here ▸ hf))
  left
  apply offerBack k q c a (b+1) (t/4) d (by omega) (by omega)
  intro i hi hi'
  obtain ⟨f,hf'⟩ := flagExists c a i (active i (by omega))
  refine ⟨?_,f,hf',?_⟩
  · change decide (i = c.2.2/4) = false
    exact decide_eq_false (by omega)
  · intro eq
    subst i
    exact emitted c a t d low high key f hf'

theorem endpointOffer (k : Fin 3) (q : ℕ) (c : Case) (a : Data) (b : ℕ)
    (hb : b = c.2.2/4) (active : ∀ i < 11, ∃ x, x ∈ a.flags i)
    (fi : FlagIn) (hf : fi ∈ (matrixBlock c a b).flags) (H : ℕ → ℚ)
    (live : ∀ i < 6, H i ≠ 0 → i+1 ≤ (if c.1 then 2 else 6) ∧
      c.2.2+i+1 < 44 ∧ ∀ x ∈ a.flags ((c.2.2+i+1)/4), x.forced ((c.2.2+i+1)%4) ≠ none) :
    Offered (alternatives (inputs k q c a) b fi) H := by
  refine ⟨(offers _ _ _ _).mpr (Or.inl rfl),?_⟩
  intro i hi hn
  obtain ⟨hw,ht,op⟩ := live i hi hn
  constructor
  · exact dayOffer k q c a b (c.2.2+i+1) (i+7) (by omega) ht active (by omega) (by omega)
      (Or.inr ⟨by omega,op⟩) fi hf
  · intro j hj
    exact dayOffer k q c a b (c.2.2+j+1) (j+1) (by omega) (by omega) active (by omega)
      (by omega) (Or.inl (by omega)) fi hf

#print axioms dayOffer
#print axioms endpointOffer
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands.Dated
