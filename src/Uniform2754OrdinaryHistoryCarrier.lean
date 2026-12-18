import Uniform2754OrdinaryHistoryLinks
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths Paired
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

theorem determined {f : FrameOf} {x y : Site} {a : ℕ} {z : ℤ}
    (h : f.atSite a x z) (g : f.atSite a y z) : x=y := by
  apply Fin.ext
  cases e : f.reverse <;> simp [FrameOf.atSite,Geometry.same,Geometry.orient,e] at h g <;> omega

variable {X : Type} {k : Fin 3} {r : Ticket} {j : ℕ} {p : X → Path} {s : Fin 3}

def arrival (j : ℕ) (s i : Fin 3) := j+1+level (far s) (near s) i

structure Carrier (p : X → Path) (k : Fin 3) (r : Ticket) (j : ℕ) (s : Fin 3) where
  bit : Bool
  S : Fin 3 → Finset X
  M : Fin 3 → ℚ
  old : ∀ i,Sparse p blank (S i) (arrival j s i) (M i)
  loc : ∀ i,∀ l ∈ S i,(firstFrame k r j).atSite (level (far s) (near s) i)
    ((p l).site (arrival j s i)) (startSite (near s) bit.toNat i)

def source {u b : ℕ} {key : X → Fin u} (bit : Bool)
    (T S : Fin 3 → Finset X) (M : Fin 3 → ℚ) (g : Fin 3 → Status)
    (hw : ((Event.path k r).site 0).val < u)
    (old : ∀ i,Paired.History p key (Event.path k r) (T i) b (M i) (g i))
    (sub : ∀ i,S i ⊆ T i) (ne : ∀ i,(S i).Nonempty)
    (times : ∀ i,Partial.ready b (arrival j s i) (g i) ∧ arrival j s i ≤ 44)
    (loc : ∀ i,∀ l ∈ S i,(firstFrame k r j).atSite (level (far s) (near s) i)
      ((p l).site (arrival j s i)) (startSite (near s) bit.toNat i)) :
    Carrier p k r j s where
  bit := bit
  S := S
  M := fun i => M i * Partial.startPin u b (arrival j s i) (g i)
  old := by
    intro i
    obtain ⟨l,h⟩ := ne i
    exact Partial.initialPin hw (old i) (sub i) (times i).1 (times i).2
      (fun a ha => determined (loc i a ha) (loc i l h))
  loc := loc

structure Chain (A : Carrier p k r j s) where
  goal : Destination k r j
  agree : goal.bit=A.bit
  tail : List Partial.Pin
  good : Partial.valid (j+1+goal.d) tail
  W : Fin 3 → Finset X
  sub : ∀ i,W i ⊆ A.S i
  land : ∀ i,∀ v ∈ W i,(p v).site (j+1+goal.d) = goal.path.site (j+1+goal.d)
  follow : ∀ i,∀ v ∈ W i,Partial.visits (p v) tail

variable {A : Carrier p k r j s}

def Chain.fee (x : Chain A) := Partial.factor (j+1+x.goal.d) x.tail

theorem factorNonneg (t : ℕ) (l : List Partial.Pin) : 0 ≤ Partial.factor t l := by
  induction l generalizing t with
  | nil => simp [Partial.factor]
  | cons a l ih =>
    rw [Partial.factor]
    exact mul_nonneg (by unfold Partial.siteRate;positivity) (ih _)

theorem chainFee (x : Chain A) {i : Fin 3} {q : ℚ} (h : Pays p s x.goal i q) :
    ((x.W i).card:ℚ) ≤ A.M i*q*x.fee := by
  have loc := A.loc i
  rw [←x.agree] at loc
  have b := h (A.S i) (x.W i) (A.M i) (A.old i) (x.sub i)
    (fun l hl => loc l (x.sub i hl)) (x.land i)
  exact Partial.chain b (x.land i) x.tail x.good (x.follow i)

#print axioms source
#print axioms chainFee
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
