import Uniform2752LargeSweepTape
import Uniform2752LargeSweepLabels

set_option autoImplicit false
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
open Finset
noncomputable section

open _root_.Short2755.Primary.RootGame.Alias29.Contacts

variable {Y : Type} {p : Y → Path} {μ : Y → ℚ} {S : Finset Y}
  {D u : ℕ} {M : ℚ}

/-- Chronologically adjacent prescriptions for one label. The next
departure is the end of the fixed bits following this arrival. -/
structure Hop where
  leg : Leg
  stop : ℕ

def Hop.price (a : Hop) := a.leg.mass / 2^(a.stop-a.leg.start)

def followsTape (p : Y → Path) (S : Finset Y) (D : ℕ) : ℕ → List Hop → Prop
  | _, [] => True
  | t, a :: rest =>
    a.leg.finish = t ∧ a.leg.live ∧ a.leg.start ≤ a.stop ∧ a.stop ≤ D ∧
    (∀ x ∈ S, ((p x).site a.leg.finish).val = a.leg.src) ∧
    (∀ x ∈ S, ((p x).site a.leg.start).val = a.leg.dst) ∧
    (∀ x ∈ S, ∀ y ∈ S, ∀ i, a.leg.start ≤ i → i < a.stop →
      (p x).dir i = (p y).dir i) ∧ followsTape p S D a.stop rest

theorem chain_price (as : List Hop) (old : TapeCap p μ (fun _ => ()) S D u M)
    (ok : followsTape p S D u as) :
    ∑ x ∈ S, μ x ≤ M * (as.map Hop.price).prod := by
  induction as generalizing u M with
  | nil => simpa using tape_total old
  | cons a rest ih =>
    rw [followsTape] at ok
    obtain ⟨rfl,live,arrive,stop,src,dst,fix,tail⟩ := ok
    rw [List.map_cons,List.prod_cons,← mul_assoc]
    exact ih (tape_leg a.leg old (Finset.Subset.refl S) live arrive stop src dst fix) tail
variable {S L X Y : Type} [Fintype L] [DecidableEq L] [Fintype Y]

/-- A label can be unused, impossible, or have a first prescription
followed by a list of transitions constrained on that same tape. -/
def witnessed (p : Y → Path) (μ : Y → ℚ) (W : Finset Y) (D : ℕ) (c : ℚ) :=
  (W = ∅ ∧ 0 ≤ c) ∨
  ∃ t M hs, t ≤ D ∧ TapeCap p μ (fun _ => ()) W D t M ∧ followsTape p W D t hs ∧
    M * (hs.map Hop.price).prod ≤ c

theorem witnessed_mass {p : Y → Path} {μ : Y → ℚ} {W : Finset Y} {D : ℕ} {c : ℚ}
    (h : witnessed p μ W D c) : ∑ x ∈ W, μ x ≤ c := by
  rcases h with ⟨rfl,hc⟩ | ⟨t,M,hs,_,cap,ok,le⟩
  · simpa using hc
  · exact (chain_price hs cap ok).trans le

/-- Guard-tested labels stop before the column bit at turn 44.
Other labels may supply a complete marker at date 45. -/
def tapeHorizon (tested : Bool) : ℕ := if tested then 44 else 45

theorem witnessed_labels {n : ℕ} (v : Fin n → Contact S L X) (s : S)
    (I : Finset (L → Y)) (μ : L → Y → ℚ) (W : (Fin n → L) → L → Finset Y)
    (p : L → Y → Path) (tested : (Fin n → L) → L → Bool) (hμ : ∀ l y, 0 ≤ μ l y)
    (hit : ∀ a ∈ I, ∃ f, ∀ l, a l ∈ W f l)
    (cost : ∀ f l, witnessed (p l) (μ l) (W f l)
      (tapeHorizon (tested f l)) (labelPrice v s f l)) :
    ∑ a ∈ I, ∏ l, μ l (a l) ≤ assignments (List.ofFn v) s :=
  labels_cover v s I μ W hμ hit (fun f l => witnessed_mass (cost f l))

#print axioms witnessed_labels
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
