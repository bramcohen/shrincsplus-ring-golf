import Uniform2754IncompletePathSend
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
namespace PathBill
variable {k : Fin 3} {i : ℕ} {P : Sample n → Prop}

theorem Past.onHelpers (m : Past k t P) (E : Sample n → Prop) (w : ℚ)
    (bound : ∀ b (H : Ticket → Prop), Exposed k t H →
      probability (fun x => H x ∧ E (b,x)) ≤ probability H * w) :
    probability (fun z => P z ∧ E z) ≤ probability P * w := by
  rw [probability,avgProd,probability,avgProd,mul_comm _ w,←avgTimes]
  apply avgMono
  intro b
  rw [mul_comm w]
  exact bound b _ (m.bits b)

theorem Past.align (m : Past k t P) (le : t ≤ i) (hi : i < 44) (short : i+1-t ≤ 11)
    (j : Fin n) : probability (fun z => P z ∧ aligned k i j z) ≤
      probability P * (1/2^(i+1-t)) := by
  apply m.onHelpers (aligned k i j)
  intro b H e
  have u := alternatePin e le (by omega : i < 46) (Sibling (Event.path k (b j)) i)
  rw [min_eq_right short] at u
  refine le_trans (probMono ?_) u
  exact fun x h => ⟨h.1,Eq.symm h.2⟩

#print axioms Past.align
end PathBill
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
