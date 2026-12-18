import Alias29ContactsOrigin
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Contacts Finset
set_option maxHeartbeats 700000
set_option maxRecDepth 8000

inductive Stage where
  | centered
  | pending
  | released (a i : ℕ) (wide mark : Bool)
deriving Repr, DecidableEq

namespace Stage
def live : Stage → Bool
  | centered => true
  | _ => false

def factor (u : ℕ) : Stage → ℕ
  | centered => 1
  | pending => u-1
  | released _ _ wide mark => credit wide mark

def rate (u b i : ℕ) : Stage → ℚ
  | centered => 1
  | pending => startRate u b
  | released a _ _ mark => incomingRate (b-a) i mark / (4096:ℚ)

def guardRate : Stage → ℚ
  | centered => 0
  | pending => 1/2048
  | released a _ _ mark => terminalRate (11-a) mark / (2048:ℚ)

def after (b : ℕ) (r : Run) (mark : Bool) (old : Stage) : Stage :=
  if r = .dark then old else if (r.atSlot 3).live then centered
  else released b (r.finalBit-1) r.wide mark

theorem factorPos (g : Stage) {u : ℕ} (hu : Width u) : 0 < g.factor u := by
  cases g with
  | centered => exact Nat.zero_lt_one
  | released => exact charged _ _
  | pending => rcases hu with rfl|rfl|rfl <;> decide

theorem ratePos (g : Stage) (u b i : ℕ) : 0 ≤ g.rate u b i := by
  cases g <;> simp only [rate,startRate] <;> positivity

theorem guardPos (g : Stage) : 0 ≤ g.guardRate := by
  cases g <;> simp only [guardRate] <;> positivity

end Stage

variable {X : Type} {u : ℕ} (p : X → Path) (key : X → Fin u)
  (w : Path) (S : Finset X) (b : ℕ) (M : ℚ)

def History (g : Stage) : Prop :=
  (∀ x ∈ S, (p x).site (4*b) = w.site (4*b) ↔ g.live = true) ∧
  match g with
  | .centered => Sparse p blank S (4*b) M
  | .pending => Sparse p key S 0 (M/((u-1:ℕ):ℚ)) ∧
      ∀ x ∈ S, (p x).site 0 ≠ w.site 0 ∧ ((p x).site 0).val = (key x).val
  | .released a i wide mark => Sparse p blank S (4*a+i+1) (M/credit wide mark) ∧
      a < b ∧ i < 4 ∧ ∀ x ∈ S, Release (unitTape (p x)) w (4*a+i) () wide

theorem sameSite {a z : Path} {t : ℕ} {wide : Bool}
    (e : Release (unitTape a) w t () wide) (f : Release (unitTape z) w t () wide) :
    a.site (t+1)=z.site (t+1) := by
  have := (a.site (t+1)).isLt
  have := (z.site (t+1)).isLt
  simp only [Release,unitTape,Geometry.same] at e f
  exact Fin.ext (by omega)

theorem current {a : Path} {r : Run} (m : Models a w (4*b) r) :
    (a.site (4*b)=w.site (4*b) ↔ (r.atSlot 0).central=true) ∧
    (a.site (4*(b+1))=w.site (4*(b+1)) ↔ (r.atSlot 3).live=true) := by
  rw [←m.2 0 (by decide),←m.2 3 (by decide),carry,sameCenter,sameCenter]
  simp [Nat.mul_add]

theorem liveResult {r : Run} (d : r ≠ .dark) (g : Stage) (mark : Bool) :
    (g.after b r mark).live = (r.atSlot 3).live := by
  rw [Stage.after,if_neg d]
  cases (r.atSlot 3).live <;> rfl

theorem darkStep {T : Finset X} {g : Stage} (old : History p key w S b M g)
    (sub : T ⊆ S) (m : ∀ x ∈ T, Models (p x) w (4*b) .dark) :
    History p key w T (b+1) M g := by
  have c : ∀ x ∈ T, (p x).site (4*(b+1))= w.site (4*(b+1)) ↔ g.live=true := by
    intro x hx
    obtain ⟨a,z⟩ := current w b (m x hx)
    exact z.trans (a.symm.trans (old.1 x (sub hx)))
  refine ⟨c,?_⟩
  cases g with
  | centered =>
    intro V v _
    have e : V = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact Bool.false_ne_true ((current w b (m x (v hx))).1.mp ((old.1 x (sub (v hx))).mpr rfl))
    simpa [e] using sparseNonneg p (show Sparse p blank S (4*b) M from old.2)
  | pending => exact ⟨sparseMono p old.2.1 sub le_rfl,fun x h => old.2.2 x (sub h)⟩
  | released a i wide mark =>
    exact ⟨sparseMono p old.2.1 sub le_rfl,Nat.lt_succ_of_lt old.2.2.1,old.2.2.2.1,
      fun x h => old.2.2.2.2 x (sub h)⟩
theorem liveStop {r : Run} (v : r.valid) (h : (r.atSlot 3).live=true) :
    r.finalBit=4 ∧ r.wide=false := by
  cases r <;> simp only [Run.atSlot,Run.wide,Run.valid,Run.finalBit] at *
    <;> (try split_ifs at h) <;> simp only [Event.live,Bool.false_eq_true] at * <;> first | contradiction | simp only [and_true] <;> omega

def boost (mark : Bool) : ℕ := if mark then 1 else 2

theorem boostEq (r : Run) (mark : Bool) :
    (r.atom (boost mark)).copies = (r.atom 1).copies * credit r.wide mark := by
  cases r <;> cases mark <;> simp [boost,Run.atom,credit,Run.wide]

theorem chargeStep {g : Stage} {r : Run} (mark : Bool) (v : r.valid) (d : r ≠ .dark)
    (bound : Sparse p blank S (4*b+r.finalBit) M)
    (m : ∀ x ∈ S, Models (p x) w (4*b) r) :
    History p key w S (b+1) (M * credit r.wide mark) (g.after b r mark) := by
  constructor
  · intro x hx
    rw [liveResult b d]
    exact (current w b (m x hx)).2
  rw [Stage.after,if_neg d]
  split_ifs
  · rename_i h
    have l := liveStop v h
    rw [l.1] at bound
    rw [l.2]
    change Sparse p blank S (4*(b+1)) (M*credit false mark)
    simpa [Nat.mul_add,credit] using bound
  rename_i h
  dsimp only
  have o := (Run.outOrLive v d).resolve_left (fun e => h e.1)
  have q := Run.span v d
  refine ⟨?_,by omega,by omega,?_⟩
  · have z : (credit r.wide mark:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := charged r.wide mark;omega)
    rw [show 4*b+(r.finalBit-1)+1=4*b+r.finalBit by omega,mul_div_cancel_right₀ _ z]
    exact bound
  intro x hx
  have e := (m x hx).2 (r.finalBit-1) (by omega)
  rw [←e] at o
  rw [←o.2]
  exact leave _ _ _ o.1

#print axioms chargeStep
#print axioms darkStep
end Short2755.Primary.RootGame.Alias29.Reentry
