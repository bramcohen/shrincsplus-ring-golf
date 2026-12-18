import Uniform2754ChainRimVacant
import Uniform2754ChainRimTariff
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Pool Pool.BatchData Assignment
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 14000


def bigReserve (q : ℕ) := max 104 (32+6*(q-1))

def earlyK (q d e : ℕ) := if d>12 ∨ e>12 then bigReserve q else 170
def lateK (q d e : ℕ) := if d>12 ∨ e>12 then bigReserve q else 104

theorem relaxed {f : Bool → ℚ} {K : ℚ × Cost} {k l : ℕ}
    (h : quoted l f K) (le : k ≤ l) : quoted k f K := by
  obtain ⟨a,b,c,d,e,g⟩ := h
  exact ⟨a,b,c,d,(mul_le_mul_of_nonneg_right (Nat.cast_le.mpr le) b).trans e,g⟩

variable {J : Type} {q d e r : ℕ}

theorem protectedSeat (p v a z : List J) (hq : q ≤ 28) (hp : p.length ≤ 1)
    (ha : a = [] ∨ a.length+z.length < d+e-r) (hz : z.length ≤ e)
    (f : J → Bool → ℚ) (K : J → ℚ × Cost)
    (start : ∀ j ∈ p,quoted 12 (f j) (K j))
    (idle : ∀ j ∈ v,quoted 256 (f j) (K j))
    (early : ∀ j ∈ a,quoted (earlyK q d e) (f j) (K j))
    (late : ∀ j ∈ z,quoted (lateK q d e) (f j) (K j)) :
    let L := ((p++v)++a)++z
    ∀ i : Fin L.length,quoted (schedule q L.length d e r i.val) (f (L.get i)) (K (L.get i)) := by
  intro L i
  simp only [L,List.get_eq_getElem]
  by_cases iz : i.val < ((p++v)++a).length
  · rw [List.getElem_append_left iz]
    by_cases ia : i.val < (p++v).length
    · rw [List.getElem_append_left ia]
      by_cases iv : i.val < p.length
      · rw [List.getElem_append_left iv]
        refine relaxed (start _ (List.getElem_mem ..)) ?_
        rw [schedule,if_pos (show i.val = 0 by omega)]
      rw [List.getElem_append_right (Nat.le_of_not_lt iv)]
      exact relaxed (idle _ (List.getElem_mem ..)) (scheduled _ _ _ _ _ _ hq)
    rw [List.getElem_append_right (Nat.le_of_not_lt ia)]
    refine relaxed (early _ (List.getElem_mem ..)) ?_
    simp only [List.length_append] at iz ia ⊢
    unfold earlyK bigReserve schedule
    rcases ha with rfl|ha
    · simp only [List.length_nil] at iz;omega
    split_ifs <;> omega
  rw [List.getElem_append_right (Nat.le_of_not_lt iz)]
  refine relaxed (late _ (List.getElem_mem ..)) ?_
  simp only [List.length_append] at iz ⊢
  unfold lateK bigReserve schedule
  split_ifs <;> omega

section
variable [Fintype J] [DecidableEq J]

theorem arrange (L : List J) (unique : L.Nodup) (all : ∀ j,j ∈ L)
    (f : J → Bool → ℚ) (K : J → ℚ × Cost)
    (ok : ∀ i : Fin L.length,quoted (schedule q L.length d e r i.val)
      (f (L.get i)) (K (L.get i))) :
    ∃ σ : Equiv.Perm (Fin (Fintype.card J)),
    let label := fun i => (Fintype.equivFin J).symm (σ i)
    (∀ i,quoted (schedule q (Fintype.card J) d e r i.val) (f (label i)) (K (label i))) ∧
      List.ofFn (K ∘ label) = L.map K := by
  let g := unique.getEquivOfForallMemList L all
  have len : Fintype.card J = L.length := by simpa using (Fintype.card_congr g).symm
  suffices ∀ n : ℕ,∀ h : n = L.length,∀ eq : J ≃ Fin n,
      ∃ σ : Equiv.Perm (Fin n),
      let label := fun i => eq.symm (σ i)
      (∀ i,quoted (schedule q n d e r i.val) (f (label i)) (K (label i))) ∧
        List.ofFn (K ∘ label) = L.map K from this _ len _
  intro n h eq
  subst n
  refine ⟨g.trans eq,?_⟩
  simp only [Equiv.trans_apply,Equiv.symm_apply_apply]
  refine ⟨ok,?_⟩
  change List.ofFn (K ∘ L.get) = _
  rw [←List.map_ofFn,List.ofFn_get]
end

#print axioms protectedSeat
#print axioms arrange
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
