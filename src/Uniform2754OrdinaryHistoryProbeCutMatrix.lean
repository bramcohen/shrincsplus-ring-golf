import Uniform2754OrdinaryHistoryProbeCutCharge
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Middle
variable {X Y I J H S : Type} [Fintype H] [Fintype S]
def extension (i : X → I) (a : X → ℚ) (U : I → H → ℚ) (x : X) (h : H) :=
  a x * U (i x) h

variable (i : X → I) (j : Y → J) (a : X → ℚ) (b : Y → ℚ)
    (L : I → S → ℚ) (R : J → S → ℚ) (U : I → H → ℚ) (V : J → H → ℚ)

theorem scale (x : X) (y : Y) :
    outer (extension i a U) (extension j b V) (x,y) =
    a x * b y * outer U V (i x,j y) := by
  simp only [outer,extension,mul_sum]
  apply sum_congr rfl
  intro h _
  ring

theorem lift (enc : Ticket → X × Y)
    (pos : ∀ x,0 ≤ a x) (nonneg : ∀ y,0 ≤ b y)
    (counts : ∀ x y,freq enc (x,y) ≤ ∑ s,(a x * L (i x) s) * (b y * R (j y) s))
    (matrix : ∀ u v,outer L R (u,v) ≤ outer U V (u,v))
    (p : X × Y) :
    freq enc p ≤ outer (extension i a U) (extension j b V) p := by
  obtain ⟨x,y⟩ := p
  refine (counts x y).trans ?_
  change outer (extension i a L) (extension j b R) (x,y) ≤ _
  rw [scale,scale]
  exact mul_le_mul_of_nonneg_left (matrix _ _) (mul_nonneg (pos x) (nonneg y))

variable [Fintype X] [Fintype Y] [DecidableEq H]
theorem compressed {k : Fin 3} {t d n : ℕ} {r : Ticket}
    (D : X → Claims) (E : Y → Claims) (f : Ticket → X × Y)
    (hd : d ≤ t) (rep : faithful d t D E k r f)
    (pos : ∀ x,0 ≤ a x) (nonneg : ∀ y,0 ≤ b y)
    (counts : ∀ x y,freq f (x,y) ≤ ∑ s,(a x * L (i x) s) * (b y * R (j y) s))
    (matrix : ∀ u v,outer L R (u,v) ≤ outer U V (u,v)) :
    avg (fun x : Bucket n => Masks.ind (deepAt t k n x r)) ≤
    grouped (n:=n) (extension i a U) (extension j b V) (before d D) (after d t E) :=
  twoParts D E f hd rep _ _ (lift i j a b L R U V f pos nonneg counts matrix)

#print axioms compressed
end Middle
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
