import Uniform2754IncompleteTerminalProjection
import Uniform2754IncompleteTerminalRaw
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
namespace Terminal
open _root_.Uniform2754.IncompleteRows (Roots Row)
open _root_.Uniform2754.IncompleteLaw (spec32)

def charge (R : Roots) (B t : ℕ) (u s : Finset (Fin n)) (e : Shape n) : ℚ :=
  (1 / 2^e.1.length : ℚ) * (∏ i ∈ s, fee t (B+(e.2 i).lag) (e.2 i).bits) *
    (∏ i ∈ u, lagPrice R u.card (t+11-B) (e.2 i).lag)

def invoice (R : Roots) (k : Fin 3) (B t : ℕ) (u s : Finset (Fin n))
    (m l : MaskRow s) (z : EndRow s) : ℚ :=
  ∑ e ∈ inventory B s, charge R B t u s e * Masks.ind (realizes k B s e m l z)

def projected (R : Roots) (k : Fin 3) (B t : ℕ) (u s : Finset (Fin n)) :=
  maskMean (fun m => maskMean (fun l => avg (invoice R k B t u s m l)))

theorem assignedBound (R : Roots) (k : Fin 3) (B t : ℕ) (u s : Finset (Fin n))
    (ok : Matches spec32 lastCode) (branch : B = 36 ∨ B = 40) :
    (assigned R k B t u s : ℚ) ≤ projected R k B t u s := by
  rw [projected,←pairLaw ok s (invoice R k B t u s)]
  change ∑ e ∈ inventory B s, roleWeight R k B t u s e ≤ _
  unfold invoice
  rw [avg,sum_comm,Finset.sum_div]
  apply sum_le_sum
  intro e _
  change charge R B t u s e * probability (fun d => selected k B s d e) ≤
    avg (fun d => charge R B t u s e * Masks.ind
      (realizes k B s e (compare9 s d) (compare10 s d) (guardColumn s d)))
  rw [avgTimes]
  refine mul_le_mul_of_nonneg_left (probMono (Q:=fun d =>
    realizes k B s e (compare9 s d) (compare10 s d) (guardColumn s d))
    (fun _ => realizesOfSelected branch)) ?_
  unfold charge fee base lagPrice
  positivity

theorem rawOfProjected (A : Row t) (k : Fin 3) (B : ℕ)
    (ok : Matches spec32 lastCode) (branch : B = 36 ∨ B = 40)
    (bound : ∀ u : Finset (Fin n), u.card ≠ 1 → ∀ s ∈ eligible u,
      projected A.roots k B (t+11) u s ≤ (directCost A B u.card s.card 0 : ℚ)) :
    Raw A k n B := by
  intro u ne s hs
  exact (assignedBound _ _ _ _ _ _ ok branch).trans (bound u ne s hs)

#print axioms rawOfProjected
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
