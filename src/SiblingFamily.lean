import SiblingEnvelope
namespace Short2755.Primary.Trio.Track.Both
open Windows ShrincsGolfCandidate.CodeW Credit Coverage Finset
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank TrioCross
open _root_.Short2755.Primary.Trio.Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

variable (i : Fin 31) (x : Phys)
def codeOf (B : Helpers i) := fun j => (cutStart x (B j),cut x (B j))
abbrev Prefix := Set.range (codeOf i x)
def label (B : Helpers i) : Prefix i x := ⟨_,B,rfl⟩
def rep (r : Prefix i x) := Classical.choose r.property
theorem reprEq (r : Prefix i x) : codeOf i x (rep i x r) = r.val :=
  Classical.choose_spec r.property
@[instance_reducible] def prefixes : Fintype (Prefix i x) :=
  Fintype.ofSurjective (label i x) fun r => ⟨rep i x r,Subtype.ext (reprEq i x r)⟩
attribute [local instance] prefixes

theorem member (B : Helpers i) (r : Prefix i x) :
    inside x (rep i x r) B ↔ label i x B = r := by
  rw [Subtype.ext_iff]
  change _ ↔ codeOf i x B = r.val
  rw [←reprEq i x r,funext_iff]
  simp only [codeOf,Prod.mk.injEq,inside,bucket]

theorem recover (hi : layer i = 0) :
    siblingBill i x = ∑ r : Prefix i x, umean (Helpers i) (fun B =>
      umean (Matrix (load i)) (fun R => actual i x (rep i x r) R B)) := by
  rw [←siblingExact i x hi,←umean_sum]
  apply umean_congr
  intro B
  rw [←umean_sum]
  apply umean_congr
  intro R
  simp only [actual,member]
  simp

theorem familyBound (hi : layer i = 0) (small : load i ≤ 18) (hx : border x)
    (g : Prefix i x → Matrix (load i) → ℕ → ℚ)
    (h : ∀ r, Envelope i x (rep i x r) (g r)) :
    siblingBill i x ≤ ∑ r : Prefix i x, umean (Matrix (load i)) (fun R =>
      polynomial i x hx (rep i x r) (g r R)) := by
  rw [recover i x hi]
  exact sum_le_sum fun r _ => charge i x hx _ hi small (h r)

#print axioms familyBound
end
end Short2755.Primary.Trio.Track.Both
