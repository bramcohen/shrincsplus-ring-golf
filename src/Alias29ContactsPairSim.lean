import Alias29ContactsPairLinear
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Finset Paths PhysicalRanks
open scoped Classical
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 9000

variable {H : Type} [Fintype H] [DecidableEq H]
abbrev Coin := Changes × Bool
def word (x : Coin) (t : ℕ) := if h : t<11 then x.1 ⟨t,h⟩ else fun _ : Fin 4 => false
def cascade (u : ℕ) (mark : Marks H) (T : Bool → Local H) (x : Coin) : ℕ → Local H
  | 0 => T x.2
  | n+1 => linear u (11-(n+1)) (word x (11-(n+1))) mark (cascade u mark T x n)

variable (u : ℕ) (mark : Marks H) (T : Bool → Local H)
def plan (x : Coin) : Quotes H := fun b => cascade u mark T x (11-b)
theorem planPos (t : ∀ d i j g, 0 ≤ T d i j g) (x : Coin) :
    ∀ b, b≤11 → ∀ i j g, 0 ≤ plan u mark T x b i j g := by
  suffices h : ∀ n i j g, 0 ≤ cascade u mark T x n i j g from fun b _ => h (11-b)
  intro n;induction n with
  | zero => exact t _
  | succ n ih => exact fun i j g => positive _ _ _ _ i j g ih

structure Valid (u : ℕ) (mark : Marks H) (T : Bool → Local H) : Prop where
  tags : safe mark
  pos : ∀ d i j g, 0 ≤ T d i j g
  exit : ∀ (w : Path) incoming seen (g : H → Status) (π : H → Site → ℚ),
    (∀ j, Bounds (w.site 44) (π j) (g j).live.toNat (g j).guardRate) →
      due w g π incoming seen ≤ T (w.dir 43) incoming seen g

theorem planBound (k : Fin 3) (z : Core k) (d : Bool)
    (t : Valid (Event.width k) mark T) :
    QuoteBound (Event.width k) (routeOf k z) mark
      (plan (Event.width k) mark T (takeChanges (z.2,d))) := by
  refine ⟨t.tags,planPos _ mark T t.pos _,t.exit _,?_⟩
  intro b hb i j g
  let x := takeChanges (z.2,d)
  let B := Event.width k
  change _ ≤ cascade B mark T x (11-b) i j g
  rw [show 11-b=11-(b+1)+1 by omega,cascade,show 11-(11-(b+1)+1)=b by omega]
  have e : stencil b (word x b) = flipWord (routeOf k z) (4*b) := by
    rw [word,dif_pos hb]
    exact corrected k z d ⟨b,hb⟩
  rw [linear,e]
  exact le_rfl

def swap (i : Fin 11) : Bits 4 × Coin ≃ Bits 4 × Coin where
  toFun x := (x.2.1 i, Function.update x.2.1 i x.1,x.2.2)
  invFun x := (x.2.1 i, Function.update x.2.1 i x.1,x.2.2)
  left_inv x := by simp
  right_inv x := by simp

theorem independent (x : Coin) (i : Fin 11) (f : Bits 4) (n : ℕ) (h : i.val+n < 11) :
    cascade u mark T (Function.update x.1 i f,x.2) n = cascade u mark T x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have v : 11-(n+1)<11 := by omega
    have e : (⟨11-(n+1),v⟩:Fin 11)≠i := by
      intro j;have := congrArg Fin.val j;simp at this;omega
    rw [cascade,cascade,ih (by omega)]
    simp only [word,dif_pos v,Function.update_of_ne e]

#print axioms planBound
#print axioms independent
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
