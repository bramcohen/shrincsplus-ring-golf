import Uniform2752RetainedCover

/-! RetainedContact2752 §9. Expand a weighted path by change name.
One plain continuation can follow a modified local charge. The
changed continuation can only follow a plain local charge. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Paths
open Finset FirstCover
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

def changes (f : Front) (j : ℕ) (p : Change → ℚ) :=
  Front.total (f.free j) (fun t => p (.free t)) +
  Front.total (f.force j) (fun t => p (.forced t))

theorem linear (f : Front) (j : ℕ) (p q : Change → ℚ) (a b : ℚ) :
    changes f j (fun c => a*p c+q c*b) = a*changes f j p+changes f j q*b := by
  have aux (u : ℕ → ℚ) (g : ℕ → Change) :
      Front.total u (fun t => a*p (g t)+q (g t)*b) =
      a*Front.total u (fun t => p (g t)) + Front.total u (fun t => q (g t))*b := by
    simp only [Front.total,mul_sum,sum_mul,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [changes,aux (f.free j) Change.free,aux (f.force j) Change.forced,changes,changes]
  ring

variable {S A : Type}

def response (boost : Step S A → S → S → A → Change → ℚ) (w : PairVec S) :
    (ts : List (Step S A)) → S → Route ts → Change → ℚ
  | [], _, _, _ => 0
  | t::ts, i, p, c =>
    let next : Route ts := fun j => p j.succ
    t.x i (p 0).1 (p 0).2 * response boost w ts (p 0).1 next c +
    boost t i (p 0).1 (p 0).2 c * (amount w ts (p 0).1 next).1

theorem modified (boost : Step S A → S → S → A → Change → ℚ) (w : PairVec S)
    (last : ∀ i, w.2 i = 0) (f : Front) (j : ℕ)
    (ts : List (Step S A)) (i : S) (p : Route ts)
    (localY : ∀ t ∈ ts, ∀ a b z, changes f j (boost t a b z) = t.y a b z) :
    changes f j (response boost w ts i p) = (amount w ts i p).2 := by
  induction ts generalizing i with
  | nil =>
    have eq : response boost w [] i p = fun _ => 0 := by funext; rw [response]
    simp [eq,amount,changes,Front.total,last]
  | cons t ts ih =>
    let k := (p 0).1
    let z := (p 0).2
    let r : Route ts := fun s => p s.succ
    have eq : response boost w (t::ts) i p = fun c =>
        t.x i k z * response boost w ts k r c + boost t i k z c * (amount w ts k r).1 := by
      funext
      rw [response]
    rw [eq,linear,ih k r (fun a ha => localY a (List.mem_cons_of_mem _ ha)),
      localY t (by simp),amount]

end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Paths
