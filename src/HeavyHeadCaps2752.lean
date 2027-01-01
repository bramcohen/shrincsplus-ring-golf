import HeavyHeadFrame2752
import HeavySiteFirst2752

namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Direct
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open BandSites Columns
namespace Late
namespace View
variable (f : View) (tr : Bool) (b : Site)

def Allowed :=
  (guard b = false → f.offset b = 10 → 1536 ≤ f.residue b) ∧
  (guard b = true → f.offset b = 9 →
    ∃ t j : ℤ, 256 ≤ t ∧ t ≤ 511 ∧ 512 ≤ j ∧ j ≤ 1537 ∧ f.residue b = t+j)

def directPart :=
  if guard b then
    if 9 ≤ f.offset b ∧ f.offset b ≤ 19 then Guard.directCap tr (f.offset b) else 0
  else if 10 ≤ f.offset b ∧ f.offset b ≤ 19 then
    if tr then tripleDirect (f.offset b) else direct (f.offset b)
  else 0

def interiorPart :=
  if guard b then
    if 9 ≤ f.offset b ∧ f.offset b ≤ 19 then Guard.interiorCap tr (f.offset b) else 0
  else if 10 ≤ f.offset b ∧ f.offset b ≤ 19 then
    if tr then 0 else 26 * rho (f.offset b)
  else 0

theorem total : f.interiorPart tr b / 2048 + f.directPart tr b / 2048 =
    _root_.Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor.Ledger.first
      tr (guard b) (f.offset b) / 2048 := by
  unfold interiorPart directPart
    _root_.Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor.Ledger.first
  split_ifs <;> ring

theorem direct_nn : 0 ≤ f.directPart tr b := by
  have := Frame.triple_nonneg (f.offset b)
  have h := Frame.direct_nonneg (f.offset b)
  unfold directPart Guard.directCap
  split_ifs <;> first | assumption | norm_num

theorem interior_nn : 0 ≤ f.interiorPart tr b := by
  have h := rho_nonneg (f.offset b)
  unfold interiorPart Guard.interiorCap
  split_ifs <;> positivity

def pool (tr : Bool) := if tr then early else donors
def cost (tr : Bool) (n : ℕ) (x : Arc) : ℚ :=
  if tr then (raw n x : ℚ) else price n x

theorem table (ok : f.Allowed b) (win : f.Window b) {S : Finset Arc}
    (m : Minimal S) (sub : S ⊆ pool tr)
    (hit : ∀ x ∈ S, Hit (f.offset b) (f.residue b) x) :
    ∑ x ∈ S, cost tr (f.offset b) x ≤ f.directPart tr b := by
  cases g : guard b
  · have w : 10 ≤ f.offset b ∧ f.offset b ≤ 19 := by simpa [Window,g] using win
    have range : f.offset b = 10 → 1536 ≤ f.residue b ∧ f.residue b ≤ 2048 :=
      fun e => ⟨ok.1 g e,by unfold residue coord; omega⟩
    rw [directPart,g,if_neg (by decide : false ≠ true),if_pos w]
    cases tr
    · exact direct_sum m sub hit w.1 range
    exact triple_sum m sub hit w.1 range
  have w : 9 ≤ f.offset b ∧ f.offset b ≤ 19 := by simpa [Window,g] using win
  have dst : Guard.Destination (f.offset b) (f.residue b) := ⟨w.1,ok.2 g⟩
  rw [directPart,g,if_pos rfl,if_pos w]
  cases tr
  · exact Guard.mixed dst m sub hit
  exact Guard.triples_bound dst m sub hit
end View

end Late
#print axioms Late.View.total
#print axioms Late.View.direct_nn
#print axioms Late.View.interior_nn
#print axioms Late.View.table
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Direct
