import Uniform2754HighSourceOrbitLateSplit
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
open Finset Contacts Batch Twin
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 19000
set_option linter.constructorNameAsVariable false
variable {n : ℕ} (k : Fin 3) (i : ℕ) (y : Ticket)
variable (u : Joint.Query) (C : Programs (firstFrame k y i) k (i+1) u)
 (F : Ticket → Demands u C (n-3))
structure LateBook (n : ℕ) where
 c : ℕ
 t : Fin 46
 out : Shape → Option Bool
 u : Joint.Query
 age : u.floorAge = floor k i
 C : Programs (firstFrame k y i) k (i+1) u
 init : ∀ a d s e,(C a d s e).P=tight s (firstFrame k y i) k (i+1)
 F : Bucket 3 → Ticket → Demands u C (n-3)
 nn : ∀ x z a d s e g j r,0 ≤ F x z a d s e g j r
 duty : ∀ x a d,a+d≤u.total → ∀ s e,e ∈ Joint.terms → ∀ g j,
  booked (C a d s e).P ((C a d s e).L j) ((C a d s e).A j) g x →
  ∀ r : Bucket (n-3),relax k i y r →
  ∃ v : Allocation k y (n-3) (a+u.extra),
  ∃ p : Ticket → Path,Seeded p (Event.path k y) (i+1) ∧
  ∃ S : Split (n-3) u a d,
  (∀ q,onSection (group k i y (profile k i y r)) (fun b z => F x z a d s e g j b) q ≤
    (C a d s e).w j * withLate u a d S q) ∧
  ∀ q,beforeLate u a d S q ≤ onSection (group k i y (profile k i y r)) (admission k y p c v) q
 grid : Joint.Grid
 nextStep : ∀ a d, a+d≤u.total → ∀ s e,e ∈ Joint.terms.toFinset → (s=.full ∨ u.floorAge=0) →
  futureSum (C a d s e) ≤ shifted grid u.grant a d e
section
variable (W : LateBook k i y n)
end
variable (hn : 3≤n) (hi : i<44)
variable {J : Type} [Fintype J] (W : J → LateBook k i y n) (early : i<8)
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
