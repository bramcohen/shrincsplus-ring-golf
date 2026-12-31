import Alias29Profiles
namespace Short2755.Primary.RootGame.Alias29.Paths
open Contacts Finset _root_.Alias29.CDF _root_.Alias29.Transform
open scoped Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000
variable {H A : Type} [Fintype H] [Fintype A]
variable (d : H → A → Draw) (w : Path) (b : ℕ) (wt : H → A → ℕ)
def fits (j : H) (l : List Atom) :=
 ∀ (t : Quad), (∀ i, t i ≤ cap b + 1) → ∀ g : ℕ → ℕ,
   (∑ a : A, if offer d w (4*b) (fun _ => cap b) j a ≤ t then
     wt j a * g (Contacts.residue d w (4*b) j a) else 0) =
    ∑ i : Fin l.length, ∑ z : Fin (radix b),
    if visits b (l.get i) t ∧ sends b (l.get i) z t then
     (l.get i).copies * g (l.get i).stay else 0
omit [Fintype H] in
abbrev Groups (k a d : ℕ) := Fin k ⊕ Fin a ⊕ Fin d
def profiles (start boost k a d : ℕ) : Groups k a d → List Atom :=
 Sum.elim (fun _ => aligned 0) (Sum.elim (fun _ => cohort start boost false)
  (fun _ => cohort start boost true))
end Short2755.Primary.RootGame.Alias29.Paths
