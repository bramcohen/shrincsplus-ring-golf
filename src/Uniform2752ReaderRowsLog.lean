import Uniform2752ReaderRowStep
import Uniform2752ReaderCylinders

/-! ReaderRowsLog2752 §§4–5. Source rows indexed by the sign image.
The call interface is independent of the key and the raw table. -/
namespace Uniform2752.Reuse.Mask.LogRows
open ShrincsGolf Alias29.Shortage Alias29.U2754.Images
open Short2755.Primary.RootGame.FitsCert
open Uniform2752.CountScreen (newCT)
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 1600000
attribute [local irreducible] layoutDeep

namespace Step
variable {D : Finset Query} {A : Type} {l : ℕ} {R : RowLayout D A} {H : Set D}

theorem next_some_clear (hb : Bank.book ⊆ D) (s : Step R H l)
    (paid : ∀ a, Paid (R.J a) l) (zeroEq : s.zero = fun a => (paid a).zero)
    {a : A} {x : D → Ans} {o : Opp l}
    (h : s.next hb (fun a t c => ((paid a).successes t c).select) a x = some o) :
    (s.prev a x).isSome = true ∧ ¬ (s.row hb).W a x := by
  cases prev : s.prev a x with
  | none => simp [Step.next, Step.tag, prev] at h
  | some prevOut =>
    let t := tau hb l (s.tree a) x
    let c := outCarry _ s.pos prevOut (s.index a)
    have tagEq : s.tag hb a x = some (a,t,c) := by
      simp [Step.tag, prev, t, c]
    let v : R.J a → Ans := fun j => x (R.block a j)
    have hit : ((paid a).successes t c).select v = some o := by
      simpa only [Step.next, tagEq, Option.bind_some] using h
    have nz : ¬ (paid a).zero t c v := by
      unfold Cylinders.select at hit
      split at hit
      · rename_i ex
        obtain ⟨o',r,success,matchedBlock⟩ := ex
        exact (paid a).separate t c v r o' success matchedBlock
      · contradiction
    refine ⟨by simp [prev], ?_⟩
    rintro ⟨_,t',c',same,zero⟩
    change s.tag hb a x = some (a,t',c') at same
    rw [tagEq] at same
    have eq := Option.some.inj same
    simp only [Prod.mk.injEq, eq_self, true_and] at eq
    change s.zero a t' c' v at zero
    rw [zeroEq, ← eq.1, ← eq.2] at zero
    exact nz zero

end Step

variable {D : Finset Query} (hb : Bank.book ⊆ D) (C : Calls D)

def rec3 (y : D → Ans) : Option (Opp 3) :=
  (C.ht3 (tau hb 3 0 y)).select fun j => y j.val

theorem rec3_hi (y z : D → Ans) (h : ∀ d ∈ (layoutDeep D).fixed, y d = z d) :
    rec3 hb C y = rec3 hb C z := by
  have hj : (fun j : J_HT3 D => y j.val) = (fun j : J_HT3 D => z j.val) :=
    funext fun j => h _ (top_fixed j)
  unfold rec3
  rw [tau_fixed hb 3 0 (by decide) h, hj]

def top : Step (layoutDeep D).top (upperHiTop (layoutDeep D)) 2 where
  tree d := d.val
  index d := d
  prev _ := rec3 hb C
  zero d := (C.ht2 d).zero
  hi _ := rec3_hi hb C
  fixed := fun _ h => h
  small := by decide
  pos := by decide

def suffix : Step (layoutDeep D).suffix (upperHiSuffix (layoutDeep D)) 1 where
  tree s := s.1.val + 512 * s.2.val
  index s := s.1
  prev s := (top hb C).next hb (fun d t c => ((C.ht2 d).successes t c).select) s.2
  zero s := (C.ht1 s).zero
  hi s := (top hb C).next_hi hb (fun d t c => ((C.ht2 d).successes t c).select) s.2
  fixed := fun _ h => .inl h
  small := by decide
  pos := by decide

def branch : Step (layoutDeep D).branch (upperHiBranch (layoutDeep D)) 0 where
  tree b := b.1.val + 1024 * (b.2.1.val + 512 * b.2.2.val)
  index b := b.1
  prev b := (suffix hb C).next hb (fun s t c => ((C.ht1 s).successes t c).select) b.2
  zero b := (C.ht0 b).zero
  hi b := (suffix hb C).next_hi hb (fun s t c => ((C.ht1 s).successes t c).select) b.2
  fixed := fun _ h => .inl (.inl h)
  small := by decide
  pos := by decide

def Ut₀ := (top hb C).row hb
def Us₀ := (suffix hb C).row hb
def Ub₀ := (branch hb C).row hb

def rec0 := (branch hb C).next hb (fun b t c => ((C.ht0 b).successes t c).select)

theorem rec0_hi (b : Branch) (y z : D → Ans) (h : ∀ d ∈ upperHiLeaf (layoutDeep D), y d = z d) :
    rec0 hb C b y = rec0 hb C b z :=
  (branch hb C).next_hi hb (fun a t c => ((C.ht0 a).successes t c).select) b y z h

def Uo₀ : OwnerRow (layoutDeep D) where
  T := P × Fin (newCT 0)
  N := Σ p, (layoutDeep D).leaf.J p → Ans
  t p y := (p, ((rec0 hb C p.2 y).map fun o => outCarry 0 (by decide) o p.1).getD ⟨0, by decide⟩)
  nb p y := ⟨p, fun j => y ((layoutDeep D).leaf.block p j)⟩
  exitOne t n := t.1 = n.1 ∧ C.ownerExitOne n.1 t.2 n.2
  t_hi p y z h := by rw [rec0_hi hb C p.2 y z h]
  nb_F p y z h := congrArg (Sigma.mk p) (funext fun j => h _ ((layoutDeep D).leaf.own p j))

theorem nb_install (p : P) (y : D → Ans) (v : (layoutDeep D).leaf.J p → Ans) :
    (Uo₀ hb C).nb p (((layoutDeep D).leaf.place p).install y v) =
      (⟨p,v⟩ : Σ p, (layoutDeep D).leaf.J p → Ans) :=
  congrArg (Sigma.mk p) (funext fun j => ((layoutDeep D).leaf.place p).fresh y v j)


#print axioms Step.next_some_clear

end
end Uniform2752.Reuse.Mask.LogRows
