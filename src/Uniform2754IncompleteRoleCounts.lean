import Uniform2754IncompleteCutDot
import Uniform2754IncompleteNames
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
open _root_.Uniform2754.IncompleteRows (Row Roots)
set_option maxHeartbeats 2300000

def eligible (u : Finset (Fin n)) :=
  univ.filter (fun s : Finset (Fin n) => s.Nonempty ∧ u ∈ marksFor s)

theorem containsMarks {u s : Finset (Fin n)} (m : s ∈ eligible u) : u ⊆ s := by
  rcases mem_insert.mp (mem_filter.mp m).2.2 with rfl | x
  · exact empty_subset _
  exact mem_powerset.mp (mem_filter.mp x).1

theorem eligibleCount (u : Finset (Fin n)) (h : ℕ) :
    ((eligible u).filter (fun s => s.card = h)).card ≤ (n-u.card).choose (h-u.card) := by
  have c := card_powersetCard (h-u.card) (uᶜ)
  rw [card_compl,Fintype.card_fin] at c
  rw [← c]
  apply card_le_card_of_injOn (fun s => s \ u)
  · intro s m
    obtain ⟨q,rfl⟩ := mem_filter.mp m
    exact mem_powersetCard.mpr ⟨fun i e => mem_compl.mpr (mem_sdiff.mp e).2,
      card_sdiff_of_subset (containsMarks q)⟩
  intro s a v b eq
  have sa := containsMarks (mem_filter.mp a).1
  have vb := containsMarks (mem_filter.mp b).1
  change s \ u = v \ u at eq
  rw [← sdiff_union_of_subset sa,eq,sdiff_union_of_subset vb]

def fixedCost (h r : ℕ) (c : ℚ≥0) : ℚ :=
  (r.factorial:ℚ) * (h-r).factorial / 2^(11*h) * c

theorem sumNames (u : Finset (Fin n)) (hi : n ≤ 28) (C : ℕ → ℚ≥0) :
    ∑ s ∈ eligible u, fixedCost s.card u.card (C s.card) ≤
      ∑ h ∈ range 29, (_root_.Uniform2754.IncompleteRows.names n h u.card : ℚ) * C h := by
  have maps (s : Finset (Fin n)) (_ : s ∈ eligible u) : s.card ∈ range 29 := by
    have h := card_le_univ s
    rw [Fintype.card_fin] at h
    exact mem_range.mpr (by omega)
  rw [← sum_fiberwise_of_maps_to maps]
  refine sum_le_sum fun h _ => ?_
  let X := (eligible u).filter (fun s => s.card = h)
  by_cases ne : X.Nonempty
  · obtain ⟨s,m⟩ := ne
    obtain ⟨a,eq⟩ := mem_filter.mp m
    have l := card_le_card (containsMarks a)
    have b := card_le_univ s
    rw [Fintype.card_fin] at b
    have rep : ∀ v ∈ X, fixedCost v.card u.card (C v.card) = fixedCost h u.card (C h) :=
      fun v hv => by rw [(mem_filter.mp hv).2]
    rw [sum_congr rfl rep,sum_const,nsmul_eq_mul]
    refine le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (eligibleCount u h))
      (by unfold fixedCost; positivity)) ?_
    rw [_root_.Uniform2754.IncompleteRows.names,if_pos (by omega : u.card ≤ h ∧ h ≤ n),Nat.descFactorial_eq_factorial_mul_choose]
    unfold fixedCost
    push_cast
    exact le_of_eq (by ring)
  unfold X at ne
  rw [not_nonempty_iff_eq_empty.mp ne,sum_empty]
  positivity

theorem chargeRoles (R : Roots) (k : Fin 3) (B t : ℕ) (u : Finset (Fin n))
    (hi : n ≤ 28) (C : ℕ → ℚ≥0)
    (per : ∀ s ∈ eligible u, (∑ e ∈ inventory B s, roleWeight R k B t u s e) ≤
      fixedCost s.card u.card (C s.card)) :
    roleSum R k B t u ≤ ∑ h ∈ range 29, (_root_.Uniform2754.IncompleteRows.names n h u.card : ℚ) * C h := by
  refine le_trans ?_ (sumNames u hi C)
  refine le_trans ?_ (sum_le_sum per)
  rw [roleSum,eligible,sum_filter,sum_filter]
  apply sum_le_sum
  intro s _
  by_cases m : u ∈ marksFor s <;> simp [m]

#print axioms chargeRoles
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
