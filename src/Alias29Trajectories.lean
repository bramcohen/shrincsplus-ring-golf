import Alias29Batch
import Alias29Product
namespace Short2755.Primary.RootGame.Alias29.Load
open Windows Distinct Census Finset RateAudit _root_.Alias29 Moment
open ShrincsGolfCandidate.CodeW Batch _root_.Alias29.Digest LocalLaw
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 15000
variable {B I K : Type} [Fintype B] [Fintype I] [Fintype K]
def conditionalDraw (m : Mask (Fin 512)) (t : Carry) (f : Place → Ticket → ℚ) :=
  umean Answer (oneDraw m t f) / odds m

theorem conditioned (m : Mask (Fin 512)) (t : Carry)
    (g : (c : Place → ℕ) → Body c → ℚ) (n : ℕ) :
    batch (conditionalDraw m t) g n (fun _ => 0) default =
    roll m.law (fun u => umean (Body u) (g u)) n (fun _ => 0) := by
  have hp : 0 < odds m := by
    have := m.positive
    unfold odds copies
    positivity
  have eq (f : Place → Ticket → ℚ) :
      conditionalDraw m t f = 1*m.law.ev (fun j => umean Ticket (f j)) := by
    rw [conditionalDraw,exactDraw,one_mul,mul_div_cancel_left₀ _ hp.ne']
  simpa only [one_pow,one_mul] using batchStart _ _ _ eq g n

structure TableLaw (d : Grid B) where
  score : Fin 3 → (j : ℕ) → Bucket j → ℚ
  matchesTest : ∀ g : ℚ → ℚ, g 0 = 0 → (∀ v, 0 ≤ v → 0 ≤ g v) →
    ∀ t j, umean (Bucket j) (fun z => g (score t j z)) = d.test g t j

namespace TableLaw
variable {d : Grid B} (a : TableLaw d)
variable (w : Row) (ν : Law K) (m : K → Mask (Fin 512)) (μ : Law I) (x : Place → I → ℚ)
def readAt (k : K) (u : Place → ℕ) (j : Place) (z : Bucket (u j)) :=
  if j ∈ (m k).allowed then a.score (tier j) (u j) z else 0
def Replay (t : K → Carry) := ∀ g : (Place → ℚ) → ℚ,
  μ.ev (fun i => g (fun j => x j i)) = ν.ev fun k =>
    batch (conditionalDraw (m k) (t k)) (fun u H => g (fun j => a.readAt m k u j (H j)))
      (2^40+w.cap) (fun _ => 0) default

omit [Fintype K] in theorem atOne (k : K) (u : Place → ℕ) (j : Place)
    (g : ℚ → ℚ) (h0 : g 0 = 0) (hp : ∀ v, 0 ≤ v → 0 ≤ g v) :
    umean (Bucket (u j)) (fun z => g (a.readAt m k u j z)) =
      masked tier (fun z => (m z).allowed) (d.test g) k j (u j) := by
  by_cases h : j ∈ (m k).allowed
  · simpa only [readAt,masked,if_pos h] using a.matchesTest g h0 hp (tier j) (u j)
  · simp only [readAt,masked,if_neg h,h0]
    exact umean_const _ _
theorem marginal {t : K → Carry} (h : a.Replay w ν m μ x t) : d.Marginal w ν m μ x := by
  intro g h0 hp j
  refine (h (fun v => g (v j))).trans ?_
  congr 1
  funext k
  rw [conditioned]
  refine congrArg (fun f => roll (m k).law f (2^40+w.cap) (fun _ => 0)) ?_
  funext u
  exact (FitsCert.one (fun i : Place => Bucket (u i)) j (fun z => g (a.readAt m k u j z))).trans
    (a.atOne m k u j g h0 hp)

theorem binary {t : K → Carry} (h : a.Replay w ν m μ x t) (j l : Place) (ne : j ≠ l) :
    μ.ev (fun i => lit width x j i * lit width x l i) =
      ν.ev (fun k => roll (m k).law (fun u =>
        masked tier (fun z => (m z).allowed) (d.test clipper) k j (u j) *
        masked tier (fun z => (m z).allowed) (d.test clipper) k l (u l)) (2^40+w.cap) (fun _ => 0)) := by
  refine (h (fun v => clipper (v j)*clipper (v l))).trans ?_
  congr 1
  funext k
  rw [conditioned]
  refine congrArg (fun f => roll (m k).law f (2^40+w.cap) (fun _ => 0)) ?_
  funext u
  exact (FitsCert.two (fun i : Place => Bucket (u i)) j l ne (fun z => clipper (a.readAt m k u j z))
    (fun z => clipper (a.readAt m k u l z))).trans
    (congrArg₂ (· * ·) (a.atOne m k u j clipper zero pos) (a.atOne m k u l clipper zero pos))
#print axioms binary
#print axioms marginal
end TableLaw
end
end Short2755.Primary.RootGame.Alias29.Load
