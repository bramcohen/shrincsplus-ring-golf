import Uniform2754IncompletePathPast
import Uniform2754IncompletePathRule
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
open _root_.Uniform2754.IncompletePath _root_.Uniform2754.IncompletePhase

def val (v : Qp) : ℚ := v.1 / (v.2 : ℚ)
def joint (k : Fin 3) (P : Sample n → Prop) (z : Sample n) :=
  P z ∧ Event.regular k z.1 z.2

def PaidAt (k : Fin 3) (n t : ℕ) (v : Qp) :=
  ∀ P : Sample n → Prop, Past k t P → probability (joint k P) ≤ probability P * val v

def Direct (k : Fin 3) (n : ℕ) :=
  ∀ t, 1 ≤ t → t ≤ 44 → PaidAt k n t (_root_.Uniform2754.IncompletePath.base tRet n t)

def factor (n r h : ℕ) : Qp :=
  (n * (send r).1 + tgt n r (2 ^ h) * (send r).2, (send r).2 * 2 ^ h)

def Advance (k : Fin 3) (n : ℕ) :=
  ∀ t h, 1 ≤ t → 1 ≤ h → h ≤ 11 → t+h ≤ 44 → (t-1)/4 < (t+h-1)/4 →
    ∀ P : Sample n → Prop, Past k t P →
      probability (extend k t (t+h) P) ≤ probability P * val (factor n (t+h) h)

theorem chain {k : Fin 3} (baseOk : Direct k n) (stepOk : Advance k n)
    (lo : 1 ≤ t) (hi : t ≤ 44) : PaidAt k n t (path n t) := by
  refine Steps.pathRule (P:=PaidAt k n) (q:=n) ⟨baseOk,?_⟩ lo hi
  intro a j l p h stop fresh v tail P m
  have inc : probability (joint k P) ≤ probability (joint k (extend k a (a+j) P)) := by
    apply probMono
    intro z hit
    exact ⟨⟨hit.1,fun u _ hu => hit.2.1 u (by omega)⟩,hit.2⟩
  refine inc.trans ((tail _ (m.extendTo (by omega) stop)).trans ?_)
  refine (mul_le_mul_of_nonneg_right (stepOk a j l p h stop fresh P m)
    (by unfold val; positivity : 0 ≤ val v)).trans ?_
  rw [mul_assoc]
  change _ ≤ probability P * val (qmul (factor n (a+j) j) v)
  simp only [val,qmul,Nat.cast_mul,div_mul_div_comm,le_refl]

#print axioms chain
end PathBill
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
