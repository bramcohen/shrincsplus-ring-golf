import Uniform2754OrderedStartVisit
namespace Uniform2754.OrderedStart.Pivot
open Finset
open _root_.Short2755.Primary.RootGame.Alias29
open Reentry Contacts
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option Elab.async false

variable {X I : Type} [DecidableEq I] {xs : List (Cover.Mark I)}
    {f₀ : FrameOf} {p₀ : Tapes I}
    {d b : ℕ} {p : X → Contacts.Path} {S : Finset X} {M : ℚ}

/-- For a physical cover, sum the conditional counts over active owner
sets. Each repeated key incurs one correction at its last visit. -/
theorem ticketBulk {E : Type} (Q : Finset I) (h : ℕ)
    (cover : Cover.Complete f₀ p₀ d 11 xs)
    (lo : d+10 ≤ b) (hi : b ≤ 44)
    (old : Sparse p blank S d M) (hm : 0 < M)
    {y : Site} (start : ∀ x ∈ S, (p x).site d = y)
    (f : I → X → Contacts.Path) (U : I → Finset X) (N : I → ℚ) (Y : I → Site)
    (prior : ∀ i ∈ Q, Sparse (f i) blank (U i) (d+depth xs i) (N i))
    (pos : ∀ i ∈ Q, 0 < N i)
    (marks : ∀ i ∈ Q, ∀ x ∈ U i, (f i x).site (d+depth xs i) = Y i)
    (events : Finset I → Finset E) (δ : Finset I → E → I → Site)
    (price : Finset I → E → ℚ) {C : ℚ} (hc : 0 ≤ C)
    (nn : ∀ R ∈ Q.powersetCard h, ∀ e ∈ events R, 0 ≤ price R e)
    (budget : ∀ R ∈ Q.powersetCard h, ∑ e ∈ events R, price R e ≤ C) :
    ∑ R ∈ Q.powersetCard h, ∑ e ∈ events R, price R e *
      (((fiber p S f U b R (δ R e)).card : ℚ) / (M * ∏ i ∈ R, N i)) ≤
      C * base (b-d) ^ h * ((Q.card.choose h : ℚ) +
        corrections Q.card h xs.toFinset (fun z => excess (b-d) z.i)) := by
  simp_rw [fiberMass]
  exact bulk Q xs.toFinset h (depth xs) Cover.Mark.i (slot xs) Cover.Mark.key
    (fun i _ => liveSlot i) (by omega) hi
    (fun i _ => by have := bounded cover i; omega)
    old hm start f U N Y prior pos marks events δ price hc nn budget

#print axioms ticketBulk
end
end Uniform2754.OrderedStart.Pivot
