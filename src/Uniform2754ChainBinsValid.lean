import Uniform2754ChainBinsProfile
import Uniform2754ChainHistoryTight
namespace Short2755.Primary.RootGame.Alias29.Reentry.ChainBins
open Finset Contacts Paired.ChainHistory Paths Paired.DeltaReturn
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
variable {H X : Type} [Fintype H] [DecidableEq H] {u b : ℕ}
 {p : X → Path} {key : X → Fin u} {v : Word44} {g : H → Paired.Status}
def valid (b : ℕ) (s : H → Kind) :=
 (∀ j, b = 0 → s j = .center ∨ s j = .free) ∧
 (∀ j, s j = .fresh → 2 ≤ b) ∧
 (∀ j, s j = .older → 3 ≤ b)
omit [Fintype H] [DecidableEq H] in
theorem validHistory {S : H → Finset X} {M : H → ℚ} {w : Path}
  (old : ∀ j, Paired.History p key w (S j) b (M j) (g j)) :
  valid b (fun j => kind b (g j)) := by
 have aux (j : H) :
   (b=0 → kind b (g j) = .center ∨ kind b (g j) = .free) ∧
   (kind b (g j) = .fresh → 2 ≤ b) ∧ (kind b (g j) = .older → 3 ≤ b) := by
  have h := old j
  cases e : g j with
  | centered | pending => simp [kind]
  | released a i r t =>
    rw [e] at h
    have n := h.2.2.1
    simp only [kind,ageKind,blocks]
    split_ifs <;> simp <;> omega
 exact ⟨fun j => (aux j).1,fun j => (aux j).2.1,fun j => (aux j).2.2⟩
def Check (u b : ℕ) (F G : Table H) :=
 ∀ s, valid b s → ∀ t i, i ≤ 65 → profile u b s t G i ≤ F s i
theorem validStep (hu : Width u) (p : X → Path) (key : X → Fin u) (v : Word44)
  {F G : Table H} (nz : ∀ s j, 0 ≤ G s j)
  (ok : Check u b F G) : Step p key v b F G := by
 intro g S M old _ _ i hi
 obtain ⟨t,e⟩ := profilePrice hu old nz
 exact (e i).trans (ok _ (validHistory old) t i hi)
variable [DecidableEq X]
variable [Fintype X]
end
end Short2755.Primary.RootGame.Alias29.Reentry.ChainBins
