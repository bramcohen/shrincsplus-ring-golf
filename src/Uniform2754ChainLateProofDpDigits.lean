import Uniform2754ChainLateProofDpAll
import Uniform2754ChainLateProofTraceMasks

/-! Read the eligibility, required and terminal dates from the completed block. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.StopCover
open Finset CensusDp
noncomputable section
variable {n j t : ℕ} {b : Fin 11} {A : ℕ → Finset (Fin n)}

def unpack (m : ℕ) := univ.filter fun d : Fin 4 => m.testBit d.val = true

theorem block_word (block : t/4 = b.val) (endAt : t%4 = 3 ∨ t = j)
    (off : ∀ u > j, A u = ∅) (i : Fin n) (d : ℕ) :
    (wordAt A b.val (t+1) i).testBit d = true ↔ d < 4 ∧ i ∈ A (4*b.val+d) := by
  rw [word_bit]
  constructor
  · exact fun h => ⟨h.1,h.2.2⟩
  · rintro ⟨small,mem⟩
    refine ⟨small,?_,mem⟩
    by_contra! late
    rw [off _ (by omega)] at mem
    exact notMem_empty _ mem

theorem block_unpack (block : t/4 = b.val) (endAt : t%4 = 3 ∨ t = j)
    (off : ∀ u > j, A u = ∅) (i : Fin n) :
    unpack (wordAt A b.val (t+1) i) = helperMask A b i := by
  ext d
  simp only [unpack,helperMask,localDates,mem_filter,mem_univ,true_and,
    block_word block endAt off,d.isLt]

theorem unroll_block (block : t/4 = b.val) (endAt : t%4 = 3 ∨ t = j)
    (off : ∀ u > j, A u = ∅) {l : List ℕ}
    (h : l.Perm (allMasks A b.val (t+1))) :
    (l.map unpack).Perm
      ((univ.filter fun i => helperMask A b i ≠ ∅).toList.map (helperMask A b)) := by
  have eq : tracked A b.val (t+1) = univ.filter fun i => helperMask A b i ≠ ∅ := by
    ext i
    simp only [mem_filter,mem_univ,true_and,←nonempty_iff_ne_empty,tracked_iff]
    simp only [helperMask,localDates,Finset.Nonempty,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨u,lt,e,mem⟩
      exact ⟨⟨u%4,by omega⟩,by change i ∈ A (4*b.val + u%4); rwa [show 4*b.val + u%4 = u by omega]⟩
    · rintro ⟨d,hd⟩
      have bit := (block_word block endAt off i d.val).mpr ⟨d.isLt,hd⟩
      exact ⟨_,((word_bit _ _ _ _ _).mp bit).2.1,by omega,hd⟩
  refine ((h.trans (mask_perm _ _)).map unpack).trans ?_
  rw [List.map_map,eq]
  have e : unpack ∘ wordAt A b.val (t+1) = helperMask A b :=
    funext (block_unpack block endAt off)
  rw [e]

theorem required_bit (block : t/4 = b.val) (hi : t ≤ j) (endAt : t%4 = 3 ∨ t = j)
    (off : ∀ u > j, A u = ∅) {l : List ℕ}
    (h : l.Perm (allMasks A b.val (t+1))) (d : Fin 4) :
    d ∈ requiredDates A j b ↔
      (t ≠ j ∨ d.val ≠ t%4) ∧ ∃ m ∈ l, m.testBit d.val = true := by
  simp only [requiredDates,localDates,mem_filter,mem_univ,true_and]
  have p := h.trans (mask_perm _ _)
  constructor
  · rintro ⟨lt,i,mem⟩
    have bit := (block_word block endAt off i d.val).mpr ⟨d.isLt,mem⟩
    have nz : wordAt A b.val (t+1) i ≠ 0 := by intro e; simp [e] at bit
    exact ⟨by omega,_,p.mem_iff.mpr (List.mem_map.mpr
      ⟨i,mem_toList.mpr ((nonzero_word _ _ _ _).mp nz),rfl⟩),bit⟩
  · rintro ⟨ne,m,mem,bit⟩
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp (p.mem_iff.mp mem)
    obtain ⟨_,lt,hit⟩ := (word_bit _ _ _ _ _).mp bit
    exact ⟨by omega,i,hit⟩

theorem terminal_bit (block : t/4 = b.val) (hi : t ≤ j) (endAt : t%4 = 3 ∨ t = j)
    (d : Fin 4) : d ∈ lastDateMask j b ↔ t = j ∧ d.val = t%4 := by
  simp only [lastDateMask,localDates,mem_filter,mem_univ,true_and]
  omega

#print axioms unroll_block
#print axioms required_bit
#print axioms terminal_bit
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.StopCover
