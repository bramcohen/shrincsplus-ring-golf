import Uniform2754IncompleteWavePool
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
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace EarlyCut
open _root_.Uniform2754.IncompleteRows (Roots Row blocks)
open _root_.Uniform2754.IncompleteBlockFold
open _root_.Uniform2754.BlockFold (foldVal)
variable {u s : Finset (Fin n)}

def mass (B I J : ℕ) : ℚ≥0 :=
  ∑ z ∈ states 29, if z.k+z.a = I ∧ z.u+z.c+z.d = J then
    (z.k.factorial : ℚ≥0)⁻¹ * foldVal (fun b => kernel (blocks b)) (chain B)
      (seed _root_.Uniform2754.IncompleteSeedForm.virt) z
    else 0

theorem splitStates (B h : ℕ) (w : ℕ → ℕ → ℚ≥0) :
    (∑ J ∈ range (h+1), w (h-J) J * mass B (h-J) J) =
    ∑ z ∈ states 29, if z.k+z.a+(z.u+z.c+z.d) = h then
      waveWt w z * foldVal (fun b => kernel (blocks b)) (chain B)
        (seed _root_.Uniform2754.IncompleteSeedForm.virt) z
    else 0 := by
  unfold mass
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  by_cases e : z.k+z.a+(z.u+z.c+z.d) = h
  · rw [if_pos e,sum_eq_single_of_mem (z.u+z.c+z.d) (mem_range.mpr (by omega))]
    · rw [if_pos (And.intro (by omega) rfl),waveWt,show h-(z.u+z.c+z.d) = z.k+z.a by omega,
        mul_assoc]
    intro b _ ne
    rw [if_neg (fun m => ne m.2.symm),mul_zero]
  rw [if_neg e]
  apply sum_eq_zero
  intro j m
  rw [mem_range] at m
  rw [if_neg (by omega : ¬ (z.k+z.a = h-j ∧ z.u+z.c+z.d = j)),mul_zero]

def bill (B I J : ℕ) : ℚ≥0 :=
  (I.factorial : ℚ≥0) * J.factorial * mass B I J

theorem massBound (A : Row t) (B : ℕ) (sub : u ⊆ s) :
    (∑ L ∈ s.powerset,
      share A.roots (t+22-B) (s.card-L.card) L.card u L *
        bill B (s.card-L.card) L.card / 2^(11*s.card)) ≤ cost A B u.card s.card 0 := by
  rw [cost,←splitStates B s.card (part A.roots (t+22-B) u.card 0),mul_sum,sum_powerset]
  apply sum_le_sum
  intro J m
  rw [mem_range] at m
  let I := s.card-J
  have eq (L : Finset (Fin n)) (mem : L ∈ s.powersetCard J) :
      share A.roots (t+22-B) (s.card-L.card) L.card u L *
          bill B (s.card-L.card) L.card / 2^(11*s.card) =
        (I.factorial : ℚ≥0) * J.factorial * share A.roots (t+22-B) I J u L *
          (mass B I J / 2^(11*s.card)) := by
    rw [(mem_powersetCard.mp mem).2,bill]
    unfold I
    ring
  rw [sum_congr rfl eq,←sum_mul]
  exact (mul_le_mul' (poolPrice A.roots (t+22-B) sub
    (show I+J = s.card by unfold I; omega)) (le_refl _)).trans_eq (by unfold I; ring)

#print axioms massBound
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
