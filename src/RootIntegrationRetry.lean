import RootIntegrationDecode
namespace Short2755.Primary.Grid.Join.CoverageSplit.RootInput
open ShrincsGolfCandidate.CodeW Finset Placement.Decode
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000
set_option exponentiation.threshold 5000
variable {A B : Type} [Fintype A] [Fintype B] [Nonempty A]
def readAt (e : A ↪ B) (b : B) (g : A → ℚ) (fallback : ℚ) :=
 if h : ∃ a, e a = b then g h.choose else fallback
omit [Fintype B] [Nonempty A] in
theorem onImage (e : A ↪ B) (a : A) (g : A → ℚ) (c : ℚ) :
  readAt e (e a) g c = g a := by
 unfold readAt
 rw [dif_pos (show ∃ x, e x = e a from ⟨a,rfl⟩)]
 exact congrArg g (e.injective (Exists.choose_spec (show ∃ x, e x = e a from ⟨a,rfl⟩)))
def rate (e : A ↪ B) := ((univ.map e).card : ℚ) / Fintype.card B
theorem single (e : A ↪ B) (g : A → ℚ) (c : ℚ) [Nonempty B] :
  umean B (fun b => readAt e b g c) = rate e * umean A g + (1-rate e)*c := by
 have eq : ∑ b, (readAt e b g c - c) = ∑ a, (g a - c) := by
  rw [← sum_subset (subset_univ (univ.map e)) (f := fun b => readAt e b g c - c)
   (by
      intro b _ h
      have hn : ¬ ∃ a, e a = b := by simpa [mem_map] using h
      simp [readAt,hn])]
  simp only [sum_map,onImage]
 simp only [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul] at eq
 unfold rate umean
 rw [card_map,card_univ]
 have ha : (Fintype.card A : ℚ) ≠ 0 := by positivity
 have hb : (Fintype.card B : ℚ) ≠ 0 := by positivity
 field_simp
 linarith only [eq]
end
end Short2755.Primary.Grid.Join.CoverageSplit.RootInput
