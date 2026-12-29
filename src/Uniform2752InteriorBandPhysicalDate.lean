import Uniform2752InteriorBandPhysicalStep

/-! Use a single row interface for inactive states, ordinary
dates and first dates. Inactive states carry no outgoing mass. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands
open Finset Boundary Uniform2752InteriorBandTargets Uniform2752InteriorBandValue
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {X : Type} [Fintype X] {p : Inputs} {b u q : ℕ} {B : BlockIn} {fi : FlagIn}
  {guard : ℕ → ℕ → ℚ} {H : ℕ → ℕ → ℕ → ℚ}

variable {phys : PhysicalRow} {a : ℕ → X → Address} {c : ℕ}
    {mark : X → Prop} {w : X → ℚ} {op : Op} {W : QFlags}

inductive PhysicalDate (phys : PhysicalRow) (H : ℕ → ℕ → ℕ → ℚ)
    (p : Inputs) (g : Program X) (a : ℕ → X → Address) (b : ℕ) (s : X) : Prop
  | inactive (dead : ∀ x, g.w b s x = 0)
  | ordinary {B : BlockIn} {fi : FlagIn} {d c : ℕ} {op : Op} {W : QFlags} {w : X → ℚ}
      (addr : a b s = ⟨d,fi.f,c⟩)
      (atB : p.blocks[10-b]? = some B) (nd : (B.flags.map FlagIn.f).Nodup)
      (hf : fi ∈ B.flags) (ord : B.first = false)
      (unique : ((alternatives p b fi).map Prod.fst).Nodup)
      (src : ChangeSource (p.stateAt (b+1)).1 (p.stateAt (b+1)).2 fi d op W)
      (plain : d = 0 → op = fi.plain ∧ W = (p.stateAt (b+1)).1)
      (step : PhysicalStep phys p a b c fi op W w (g.mark b s))
      (up : ∀ x, g.w b s x ≤ scale b c * w x)
  | first {B : BlockIn} {fi : FlagIn} {c : ℕ} {rate : ℕ → ℚ} {w : Change → X → ℚ}
      (addr : a b s = ⟨0,fi.f,c⟩)
      (atB : p.blocks[10-b]? = some B) (nd : (B.flags.map FlagIn.f).Nodup)
      (hf : fi ∈ B.flags) (fst : B.first = true) (hc : c ≤ 28)
      (r0 : ∀ d ∈ alternatives p b fi, 0 ≤ rate d.1)
      (cap : ∀ d, rate d ≤ H fi.f (index b c) d)
      (steps : ∀ d op W, ChangeSource (p.stateAt (b+1)).1 (p.stateAt (b+1)).2 fi d op W →
        Nonempty (PhysicalStep phys p a b c fi op W (w (d,qadvance op W fi.f)) (g.mark b s)))
      (up : ∀ x, g.w b s x ≤ scale b c * mixture (alternatives p b fi) rate w x)

theorem PhysicalDate.check {g : Program X} {s : X}
    (date : PhysicalDate phys H p g a b s)
    (h : Ends u q p guard) (fit : EntryFit p.den p.blocks phys)
    (mix : MixFit p.front p.blocks H) (hb : b < 11) :
    ∃ r : Row X X, r.Check (g.w b s) (g.mark b s)
      (continuation p a false (b+1)) (continuation p a true (b+1))
      (continuation p a false b s) (continuation p a true b s) := by
  cases date with
  | inactive dead =>
    apply scalar_row _ _ _ _ _ _ (continuation_nn _ _ _ _) (continuation_nn _ _ _ _)
    · simpa only [dead,zero_mul,sum_const_zero] using continuation_nn p a false b s
    simpa only [dead,zero_mul,sum_const_zero] using continuation_nn p a true b s
  | ordinary addr atB nd hf ord unique src plain step up =>
    simp only [continuation,addr]
    exact ordinary_check hb atB nd hf ord unique src plain _ a _ _ _ step.nn up
      (step.advance fit hb atB hf src)
  | first addr atB nd hf fst hc r0 cap steps up =>
    have raw := all_advances fit hb atB hf _ steps
    simp only [continuation,addr]
    exact first_check h mix hb atB nd hf fst hc a _ _ _ _ r0
      (fun d hd => (raw d hd).1) cap (fun d hd => (raw d hd).2) up

#print axioms PhysicalDate.check
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands
