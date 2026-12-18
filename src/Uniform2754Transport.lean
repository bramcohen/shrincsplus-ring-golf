import Uniform2754TransportMemo
namespace Uniform2754.Menu.Transport
open Finset
open scoped Classical
noncomputable section
variable {A I K S Ω : Type} [DecidableEq A] [DecidableEq K]

/-- Keep other random choices fixed. The control sees only the released value
and the symbolic first-read token. It may stop at any examined prefix. -/
structure Experiment (I K S Ω : Type) where
  key : Ω → Label → I → K
  reveal : Ω → Label → I → Option Label
  control : Ω → Control I S
  initial : Ω → S
  fuel : Ω → ℕ
  accepts : Ω → S × List I → Prop
  weight : Ω → ℚ

namespace Experiment
variable (e : Experiment I K S Ω)
def released (x : Label) (w : Ω) :=
  e.accepts w (run (e.control w) (e.key w x) (e.reveal w x) (e.fuel w) (e.initial w) [])

def Stable (E : Finset Label) : Prop :=
  ∀ w x, x ∉ E → ∀ y, y ∉ E →
    Same (e.key w x) (e.key w y) ∧ ∀ i, e.reveal w x i = e.reveal w y i

theorem stable_release {E : Finset Label} (h : e.Stable E)
    {x y : Label} (hx : x ∉ E) (hy : y ∉ E) (w : Ω) :
    e.released x w ↔ e.released y w := by
  obtain ⟨hk,hu⟩ := h w x hx y hy
  unfold released
  rw [run_eq hk (e.control w) hu]

def move {E : Finset Label} (h : e.Stable E)
    {x y : Label} (hx : x ∉ E) (hy : y ∉ E) :
    {w // e.released x w} ≃ {w // e.released y w} where
  toFun w := ⟨w.val,(e.stable_release h hx hy w.val).mp w.property⟩
  invFun w := ⟨w.val,(e.stable_release h hx hy w.val).mpr w.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable [Fintype Ω] [Fintype A]
def joint (x : Label) := ∑ w : {w // e.released x w}, mass x * e.weight w.val

omit [DecidableEq A] in
theorem at_site (a : Site A Label) (d : ℕ) (hc : Fintype.card A ≤ 25)
    (h : e.Stable (a.rivals d)) (x : Label) (hx : x ∉ a.rivals d)
    (hp : 0 < ∑ y ∈ univ \ a.rivals d, e.joint y) :
    let p := e.joint x / ∑ y ∈ univ \ a.rivals d, e.joint y
    p = mass x / norm (a.rivals d) ∧ p ≤ f ∧ p + m ≤ c ∧ 2*p ≤ c := by
  exact from_transport a d hc (fun y => {w // e.released y w})
    (fun _ w => e.weight w.val) (fun _ hu _ hv => ⟨e.move h hu hv,fun _ => rfl⟩) x hx hp
end Experiment

/-- An unchanged typed address, a unary use, or a pair use with the selected
coordinate on either side. Tags prevent cross-site comparisons. -/
abbrev Request (a : Site A Label) (J : Type) :=
  J ⊕ (↥a.seen ⊕ ((↥a.seen × Label) ⊕ (Label × ↥a.seen)))
abbrev Address (J : Type) := J ⊕ (Label ⊕ ((Label × Label) ⊕ (Label × Label)))
variable {J : Type}
def address (a : Site A Label) (d : ℕ) (x : Label) : Request a J → Address J
  | .inl j => .inl j
  | .inr (.inl i) => .inr (.inl (unary a d x i))
  | .inr (.inr (.inl (i,v))) => .inr (.inr (.inl (unary a d x i,v)))
  | .inr (.inr (.inr (v,i))) => .inr (.inr (.inr (v,unary a d x i)))

theorem address_eq (a : Site A Label) {d : ℕ} (hd : d ≤ 7) {x y : Label}
    (hx : x ∉ a.rivals d) (hy : y ∉ a.rivals d) :
    Same (address (J:=J) a d x) (address a d y) := by
  intro i j
  have h := unary_eq a hd hx hy
  rcases i with i | i | ⟨i,v⟩ | ⟨v,i⟩ <;>
    rcases j with j | j | ⟨j,w⟩ | ⟨w,j⟩ <;> simp [address,h _ _]

/-- A public answer, a permanently hidden answer, or an entry of this site. -/
def disclose (a : Site A Label) (d : ℕ) (x : Label) :
    Option Label ⊕ ↥a.seen → Option Label
  | .inl v => v
  | .inr i => hide a d x i.val

def single (a : Site A Label) (d : ℕ)
    (ctrl : Ω → Control (Request a J) S) (start : Ω → S) (n : Ω → ℕ)
    (observe : Ω → S × List (Request a J) → Prop) (wt : Ω → ℚ)
    (release : Ω → Request a J → Option Label ⊕ ↥a.seen) :
    Experiment (Request a J) (Address J) S Ω where
  key _ := address a d
  reveal w x i := disclose a d x (release w i)
  control := ctrl
  initial := start
  fuel := n
  accepts := observe
  weight := wt

theorem single_stable (a : Site A Label) {d : ℕ} (hd : d ≤ 7)
    (ctrl : Ω → Control (Request a J) S) (start : Ω → S) (n : Ω → ℕ)
    (observe : Ω → S × List (Request a J) → Prop) (wt : Ω → ℚ)
    (release : Ω → Request a J → Option Label ⊕ ↥a.seen) :
    (single a d ctrl start n observe wt release).Stable (a.rivals d) := by
  intro w x hx y hy
  refine ⟨address_eq a hd hx hy, ?_⟩
  intro i
  change disclose a d x (release w i) = disclose a d y (release w i)
  cases release w i with
  | inl => rfl
  | inr j => exact hidden a d x y j.val

#print axioms single_stable
#print axioms Experiment.at_site
#print axioms address_eq
end
end Uniform2754.Menu.Transport
