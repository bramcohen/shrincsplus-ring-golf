import Alias29Grid
import RootFitsPayload
namespace Short2755.Primary.RootGame.Alias29.Load
open Windows Distinct Census Finset RateAudit _root_.Alias29 Moment
open ShrincsGolfCandidate.CodeW
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 15000
variable {B X I K D : Type} [Fintype B] [Fintype X] [DecidableEq X] [Fintype I] [Fintype K]
  [Fintype D] [Nonempty D]
/-- A single common finite sample space suffices, using unused random digits as padding. -/
structure LocalLaw (d : Grid B) (D : Type) [Fintype D] [Nonempty D] where
  score : Fin 3 → ℕ → D → ℚ
  matchesTest : ∀ g : ℚ → ℚ, g 0 = 0 → (∀ v, 0 ≤ v → 0 ≤ g v) →
    ∀ t j, umean D (fun z => g (score t j z)) = d.test g t j

namespace LocalLaw
variable {d : Grid B} (a : LocalLaw d D)
variable (w : Row) (ν : Law K) (m : K → Mask X) (μ : Law I) (x : S0 X → I → ℚ)
def readAt (k : K) (u : S0 X → ℕ) (j : S0 X) (z : D) :=
  if j ∈ (m k).allowed then a.score (tier j) (u j) z else 0
def Replay := ∀ g : (S0 X → ℚ) → ℚ,
  μ.ev (fun i => g (fun j => x j i)) = ν.ev fun k =>
    roll (m k).law (fun u => umean (S0 X → D) (fun H => g (fun j => a.readAt m k u j (H j))))
      (2^40+w.cap) (fun _ => 0)
omit [Fintype K] in theorem atOne (k : K) (u : S0 X → ℕ) (j : S0 X)
    (g : ℚ → ℚ) (h0 : g 0 = 0) (hp : ∀ v, 0 ≤ v → 0 ≤ g v) :
    umean D (fun z => g (a.readAt m k u j z)) =
      masked tier (fun z => (m z).allowed) (d.test g) k j (u j) := by
  by_cases h : j ∈ (m k).allowed
  · simpa only [readAt,masked,if_pos h] using a.matchesTest g h0 hp (tier j) (u j)
  · simp only [readAt,masked,if_neg h,h0]
    exact umean_const _ _
theorem marginal (h : a.Replay w ν m μ x) : d.Marginal w ν m μ x := by
  intro g h0 hp j
  refine (h (fun v => g (v j))).trans ?_
  congr 1
  funext k
  refine congrArg (fun f => roll (m k).law f (2^40+w.cap) (fun _ => 0)) ?_
  funext u
  exact (FitsCert.one (fun _ : S0 X => D) j (fun z => g (a.readAt m k u j z))).trans
    (a.atOne m k u j g h0 hp)

def clipper (v : ℚ) := cut width v / 2^127
theorem zero : clipper 0 = 0 := by
  unfold clipper cut
  rw [min_eq_left (by decide +kernel : (0:ℚ) ≤ 2*width),zero_div]
theorem pos (v : ℚ) (hv : 0 ≤ v) : 0 ≤ clipper v :=
  div_nonneg (le_min hv (by decide +kernel)) (by positivity)
theorem binary (h : a.Replay w ν m μ x) (j l : S0 X) (ne : j ≠ l) :
    μ.ev (fun i => lit width x j i * lit width x l i) =
      ν.ev (fun k => roll (m k).law (fun u =>
        masked tier (fun z => (m z).allowed) (d.test clipper) k j (u j) *
        masked tier (fun z => (m z).allowed) (d.test clipper) k l (u l)) (2^40+w.cap) (fun _ => 0)) := by
  refine (h (fun v => clipper (v j)*clipper (v l))).trans ?_
  congr 1
  funext k
  refine congrArg (fun f => roll (m k).law f (2^40+w.cap) (fun _ => 0)) ?_
  funext u
  exact (FitsCert.two (fun _ : S0 X => D) j l ne (fun z => clipper (a.readAt m k u j z))
    (fun z => clipper (a.readAt m k u l z))).trans
    (congrArg₂ (· * ·) (a.atOne m k u j clipper zero pos) (a.atOne m k u l clipper zero pos))
#print axioms binary
#print axioms marginal
end LocalLaw
end
end Short2755.Primary.RootGame.Alias29.Load
