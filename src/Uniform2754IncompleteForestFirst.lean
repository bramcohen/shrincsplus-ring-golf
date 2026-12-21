import Uniform2754IncompletePrefixReplay
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {q t L : ℕ} {k : Fin 3} {j : Fin 44}

open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Forest


def edgeAt (L i : ℤ) := min (2*L) (max 0 (2*i-1))

theorem firstMoves {L i l : ℤ} (pos : 0 < L) (lo : 0 ≤ i) (hi : i ≤ L)
    (prior : l < edgeAt L i) :
    moves L 1 0 l (edgeAt L i) = {(0,i)} := by
  ext z
  obtain ⟨j,x⟩ := z
  simp only [moves,mem_filter,slotsMem,mem_singleton,Prod.mk.injEq]
  by_cases e : j = 0
  · subst j
    simp only [arcs,Cover.L,size,edgeAt] at prior ⊢
    norm_num at prior ⊢
    omega
  simp [e,show ¬j < 1 by omega]

theorem firstReplay {L : ℤ} (pos : 0 < L) (p : Spot → ℚ) (zero : ∀ i, p (0,i) = 0)
    (c : ℕ) (i l : ℤ) (lo : 0 ≤ i) (hi : i ≤ L+1) (prior : l < edgeAt L i)
    (need : Bool) (live : i = L+1 → need = false) (r : ℕ) :
    replay L 1 0 p c l (edgeAt L i) need r =
      if i+c = L+1 ∧ r = 0 then 1 else 0 := by
  have endpos (a : ℤ) (bound : a ≤ L+1) : L*size 1 ≤ edgeAt L a + 0 ↔ a = L+1 := by
    norm_num [size,edgeAt]
    omega
  induction c generalizing i l need r with
  | zero =>
    simp only [replay,endpos i hi]
    by_cases stop : i = L+1
    · simp [stop,live stop]
    simp [stop]
  | succ c ih =>
    rw [replay]
    by_cases stop : i = L+1
    · have empty : moves L 1 0 l (edgeAt L i) = ∅ := by
        exact filter_eq_empty_iff.mpr fun z _ h => (not_lt.mpr ((endpos i hi).mpr stop)) h.1
      rw [empty,sum_empty,if_neg (by omega)]
    rw [firstMoves pos lo (by omega) prior,sum_singleton,zero]
    have step : (arcs L 1).right (0,i) = edgeAt L (i+1) := by
      norm_num [arcs,size,edgeAt]
      omega
    have next : edgeAt L i + 0 < edgeAt L (i+1) := by
      unfold edgeAt
      omega
    rw [step,show (need && decide ((0:ℕ)+1 ≠ 1)) = false by simp]
    have k := ih (i+1) (edgeAt L i + 0) (by omega) (by omega) next false (fun _ => rfl)
    simp only [add_zero] at k
    have eq : i+1+(c:ℤ) = i+↑(c+1 : ℕ) := by omega
    cases r <;> simp only [liftMark,zero_mul,add_zero,k,eq]

theorem firstKey (L : ℕ) (pos : 0 < L) (p : Spot → ℚ) (zero : ∀ i, p (0,i) = 0)
    (c r : ℕ) :
    replay L 1 0 p c (-1) 0 true r = if c = L+1 ∧ r = 0 then 1 else 0 := by
  have e := firstReplay (L:=L) (by omega) p zero c 0 (-1) le_rfl (by omega)
    (by unfold edgeAt; omega) true (by intro h; omega) r
  rw [show edgeAt L 0 = 0 by unfold edgeAt; omega] at e
  rw [e]
  split_ifs <;> first | rfl | omega

#print axioms firstKey
end Forest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
