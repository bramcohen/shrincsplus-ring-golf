import Uniform2754IncompleteWaveFiber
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
def strip (base N m t : ℕ) :=
  univ.filter (fun z : Fin N × Bits m => Reentry.endpoint (base+z.1.val) m z.2 = t)

theorem stripCap (base N m t : ℕ) : (strip base N m t).card ≤ ceiling (N*2^m) := by
  refine le_trans ?_ (bandMax (base*2^m) (N*2^m) t)
  refine card_le_card_of_injOn
    (fun z => (base+z.1.val)*2^m + encode m z.2) ?_ ?_
  · intro z hz
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨?_,?_⟩,(mem_filter.mp hz).2⟩
    · dsimp only
      rw [Nat.add_mul]
      omega
    rw [←Nat.add_mul]
    exact flatten_lt (Nat.add_lt_add_left z.1.isLt _) z.2
  intro y _ z _ e
  dsimp only at e
  rcases lt_trichotomy y.1.val z.1.val with a|a|a
  · have := flatten_lt (Nat.add_lt_add_left a base) y.2
    omega
  · refine Prod.ext (Fin.ext a) (faithful _ ?_)
    rw [a] at e
    exact Nat.add_left_cancel e
  have := flatten_lt (Nat.add_lt_add_left a base) z.2
  omega

#print axioms stripCap
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
