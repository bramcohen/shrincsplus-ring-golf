import Uniform2754ChainLateProofPrunedPrice
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount
open Cover Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000

def trim (h m : ℕ) := h = 11 ∧ 12 ≤ m
def degree (h m : ℕ) := if trim h m then m-2 else m
def retain {n : ℕ} (h m : ℕ) (xs : List (Mark (Fin n))) :=
  if trim h m then kept m xs else xs

variable (k : Fin 3) {n i h m : ℕ} (x : Ticket)
theorem projection (Q : ℚ) (nonneg : 0≤Q) (A : Bucket n → Prop)
    (rate : Fin n → ℚ) (hh : h≤11)
    (each : ∀ b xs, A b → realization k x i h b xs → xs.length=m →
      probability (fun b => A b ∧ shape k (Event.path k x) i (retain h m xs) b) ≤
        Q * ∏ a ∈ owners (retain h m xs), rate a)
    (pos : ∀ a, 0≤rate a) :
    probability (bySize k x i h m A) ≤
      (templates h m).card * (Q * orderedCost univ rate (degree h m)) := by
  by_cases z : trim h m
  · obtain rfl : h = 11 := z.1
    simp only [degree,retain,z,if_true] at each ⊢
    exact bySizePruned k x Q nonneg A rate each pos
  simp only [degree,retain,z,if_false] at each ⊢
  exact bySizeBound k x Q nonneg A rate hh (by unfold trim at z;omega) each pos

#print axioms projection
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount
