import Alias29ColumnFactory
namespace Alias29.Shortage.Replay
open ShrincsGolfCandidate.Match (Shp)
open ShrincsGolfCandidate.Match.Shp (Orc)
open Short2755.Primary.RootGame.Alias29.External Short2755.Primary.RootGame.Alias29.Column
open Short2755.Primary.RootGame.Alias29.External.Experiment
open Alias29.Images.FieldTree.Sr Alias29.Images.FieldTree.Sr.Signer
open scoped Classical
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 8500
set_option exponentiation.threshold 10000
variable {D : Type} [DecidableEq D]

def Determined {s : Shp} {p : Placement D (Address s)} (a : Schedule s p) : Prop :=
  (∀ x i, ∃ j, a.left.pick x i = p.pick x j) ∧
  ∀ x y, p.pick y = p.pick x → observe p y = observe p x →
    a.left.pick y = a.left.pick x ∧ a.plan y = a.plan x

theorem prepDet (l r : Shp) (n : Nat) (p : Placement D (Branch l r)) (sp : Spacious l)
    (wl : ∀ o : Orc Node Ans l, Warm l o) (wr : ∀ o : Orc Node Ans r, Warm r o) (fuel : Nat) :
    Determined (s := .join 19 n l r) (p:=p)
      (Slice.prepare (l:=l) (r:=r) p sp n (fun x => wl (Slice.low p x))
        (fun x => wr (Slice.right p x).1) (fun _ => fuel)) := by
  constructor
  · intro x i
    exact ⟨Slice.upper l r ((slots sp (Slice.low p x)).pick i),rfl⟩
  intro x y hp ho
  change ((Slice.low p y,Slice.read p y),Slice.right p y) =
    ((Slice.low p x,Slice.read p x),Slice.right p x) at ho
  have hl := congrArg (fun a => a.1.1) ho
  have hr := congrArg Prod.snd ho
  dsimp only at hl hr
  constructor
  · change ((slots sp (Slice.low p y)).pick.trans (Slice.upper l r)).trans (p.pick y) =
      ((slots sp (Slice.low p x)).pick.trans (Slice.upper l r)).trans (p.pick x)
    rw [hl,hp]
  · let q := fun (o : Orc Node Ans l) (t : Orc Node Ans r × (ShrincsGolfCandidate.Match.Shp.Inp Node r → Ans)) =>
        planFor sp (wl o) t (wr t.1) fuel
    exact congrArg₂ q hl hr

theorem and_split {a b : Prop} {X : Type} (f : a → b → X) (h : a ∧ b) :
    And.rec (motive:=fun _ => X) f h = f h.1 h.2 := by cases h; rfl

theorem makeDet (s : Shp) (t : Tr) (et : shp t = s) (es : tr 3 = s) (ok : layout t = true)
    (p : Placement D (Address s)) : Determined (make s t et es ok p).toSchedule := by
  subst s
  cases t with
  | tip => contradiction
  | join b n l r =>
    have eb : b = 19 := by
      by_contra ne
      rw [layout.eq_def] at ok
      split at ok
      next heq => exact ne (Tr.join.inj heq).1
      · contradiction
    subst b
    change (branch l && branch r) = true at ok
    have z := Bool.and_eq_true_iff.mp ok
    unfold make
    simp only [id_eq,and_split]
    exact prepDet (shp l) (shp r) n p (spacious3 19 n (shp l) (shp r) es)
      (subject l z.1 8 0) (subject r z.2 8 1) (l.cap+r.cap)
#print axioms makeDet
end
end Alias29.Shortage.Replay
