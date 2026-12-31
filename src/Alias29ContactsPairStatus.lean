import Alias29ContactsPairTransfer
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Finset
set_option maxHeartbeats 700000
set_option maxRecDepth 8000

inductive Status where
  | centered
  | pending
  | released (a i : ℕ) (rad : ℕ) (mark : Bool)
deriving Repr, DecidableEq

namespace Status
def live : Status → Bool
  | centered => true
  | _ => false

def factor (u : ℕ) : Status → ℕ
  | centered => 1
  | pending => u-1
  | released _ _ rad mark => prepaid rad mark

def rate (u b i : ℕ) : Status → ℚ
  | centered => 1
  | pending => startRate u b
  | released a _ rad mark => enter (b-a) i (premium rad mark) / (4096:ℚ)

def guardRate : Status → ℚ
  | centered => 0
  | pending => 1/2048
  | released a _ rad mark => guard (11-a) (premium rad mark) / (2048:ℚ)

def after (b : ℕ) (r : Choice) (mark : Bool) (old : Status) : Status :=
  if r.shape = .dark then old else if (r.shape.atSlot 3).live then centered
  else released b (r.shape.finalBit-1) r.radius mark

theorem ratePos (g : Status) (u b i : ℕ) : 0 ≤ g.rate u b i := by
  cases g <;> simp only [rate,startRate] <;> positivity

theorem guardPos (g : Status) : 0 ≤ g.guardRate := by
  cases g <;> simp only [guardRate] <;> positivity

end Status

variable {X : Type} {u : ℕ} (p : X → Path) (key : X → Fin u)
  (w : Path) (S : Finset X) (b : ℕ) (M : ℚ)

def History (g : Status) : Prop :=
  (∀ x ∈ S, (p x).site (4*b) = w.site (4*b) ↔ g.live = true) ∧
  match g with
  | .centered => Sparse p blank S (4*b) M
  | .pending => Sparse p key S 0 (M/((u-1:ℕ):ℚ)) ∧
      ∀ x ∈ S, (p x).site 0 ≠ w.site 0 ∧ ((p x).site 0).val = (key x).val
  | .released a i rad mark => Sparse p blank S (4*a+i+1) (M/prepaid rad mark) ∧
      a < b ∧ i < 4 ∧ Available rad i mark ∧
      (∀ x ∈ S, Released (p x) w (4*a+i+1) rad) ∧
      ∀ x ∈ S, ∀ y ∈ S, (p x).site (4*a+i+1)=(p y).site (4*a+i+1)


theorem prepaidPos {r i : ℕ} {mark : Bool} (a : Available r i mark) :
    (0:ℚ)<prepaid r mark := by
  obtain ⟨k,_⟩ := a
  apply Nat.cast_pos.mpr; unfold prepaid;split <;> omega

theorem debit {g : Status} {r : Choice} {mark : Bool}
    (v : r.shape.valid) (d : r.shape ≠ .dark)
    (ok : Available r.radius (r.shape.finalBit-1) mark)
    (bound : Sparse p blank S (4*b+r.shape.finalBit) M)
    (m : ∀ x ∈ S, Choice.Matches (p x) w (4*b) r) :
    History p key w S (b+1) (M * prepaid r.radius mark) (g.after b r mark) := by
  constructor
  · intro x hx
    rw [Status.after,if_neg d]
    have h := (current w b (m x hx).1).2
    rw [←Choice.finish (m x hx)] at h
    split <;> simp_all only [Status.live,Bool.false_eq_true,iff_false,iff_true,Bool.not_eq_true]
  rw [Status.after,if_neg d]
  split_ifs
  · rename_i h
    have l := liveStop v h
    have y : r.radius=1 := by
      cases r with
      | plain t => simp [Choice.radius,show t.wide=false from l.2]
      | muted i o x => simp only [Choice.shape,Run.atSlot] at h;split at h <;> contradiction
    rw [l.1] at bound
    change Sparse p blank S (4*(b+1)) (M*prepaid r.radius mark)
    simpa [Nat.mul_add,prepaid,y] using bound
  rename_i h
  dsimp only
  have q := Run.span v d
  have z := prepaidPos ok
  have t : 4*b+(r.shape.finalBit-1)+1=4*b+r.shape.finalBit := by omega
  refine ⟨?_,by omega,by omega,ok,?_,?_⟩
  · rw [t,mul_div_cancel_right₀ _ z.ne']
    exact bound
  · rw [t]
    exact fun x hx => Choice.released (m x hx) d h
  · rw [t]
    exact fun x hx y hy => Choice.releasedSame (m x hx) (m y hy) d h

#print axioms debit
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
-- probe orig032 1231
