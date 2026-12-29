import SignHT3TipRoutes
import SignHT3SavedSource

/-! Check an arbitrary candidate tree against the routes in a represented
source. Each route checks a leaf nonce and the opposite values along the
way. One extra direction distinguishes a true leaf from a deeper tree. -/
namespace Alias29.U2752.Signer.Scan.HT3.Opening
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.Images.FieldTree (Node)
open Alias29.Images.FieldTree.Sr (VT)
open Uniform2752.Visit.HT3 (OpenScan route route_top)
open Alias29.U2752.Top (Top2752)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1300000

variable {s : MachineState} {i : Nat} {bs : List Bool} {v w : VT} {c : VT × VT}

private theorem Original.has_tip (h : Original s i v) : ∃ bs, TipRoute i bs := by
  induction v generalizing i with
  | low x n =>
    rw [Original] at h
    exact ⟨[],TipRoute.tip h.2.1 h.2.2.1⟩
  | up x l r ih _ =>
    rw [Original] at h
    obtain ⟨_,lo,_,left,_⟩ := h
    obtain ⟨bs,route⟩ := ih left
    exact ⟨false :: bs,TipRoute.parent lo false route⟩

theorem Original.at_tip (h : Original s i v) (a : TipRoute i bs) :
    v.path bs = v.path (bs ++ [false]) := by
  induction v generalizing i bs with
  | low x n => simp [VT.path]
  | up x l r il ir =>
    rw [Original] at h
    obtain ⟨_,_,hi,left,right⟩ := h
    rcases a.step hi with ⟨cs,⟨rfl,t⟩|⟨rfl,t⟩⟩
    · simp [VT.path,il left t]
    · simp [VT.path,ir right t]

private theorem split_path {p q : List Node × Nat} {x y : Node}
    (eq : (p.1 ++ [x],p.2) = (q.1 ++ [y],q.2)) : p = q ∧ x = y := by
  have rev := congrArg (fun a => a.1.reverse) eq
  simp only [List.reverse_append,List.reverse_singleton,List.singleton_append] at rev
  obtain ⟨last,rest⟩ := List.cons.inj rev
  have nonce := congrArg Prod.snd eq
  exact ⟨Prod.ext (by simpa using congrArg List.reverse rest) nonce,last⟩

/-- Every child label occurs on a route through its sibling. No shape
or nonce bound is assumed on the candidate. -/
theorem Original.eq_of_routes (h : Original s i v) (root : v.val = w.val)
    (check : ∀ bs, TipRoute i bs → v.path bs = w.path (bs ++ [false])) : v = w := by
  induction v generalizing i w with
  | low x n =>
    rw [Original] at h
    have eq := check [] (TipRoute.tip h.2.1 h.2.2.1)
    cases w with
    | low y m => exact congrArg₂ VT.low root (congrArg Prod.snd eq)
    | up y l r => simp [VT.path] at eq
  | up x l r il ir =>
    rw [Original] at h
    obtain ⟨_,lo,_,left,right⟩ := h
    obtain ⟨ls,lt⟩ := left.has_tip
    obtain ⟨rs,rt⟩ := right.has_tip
    cases w with
    | low y n =>
      have bad := check (false :: ls) (TipRoute.parent lo false lt)
      simp [VT.path] at bad
    | up y a b =>
      have f (bs) (t : TipRoute (2*i) bs) :
          l.path bs = a.path (bs ++ [false]) ∧ r.val = b.val :=
        split_path (check (false :: bs) (TipRoute.parent lo false t))
      have g (bs) (t : TipRoute (2*i+1) bs) :
          r.path bs = b.path (bs ++ [false]) ∧ l.val = a.val :=
        split_path (check (true :: bs) (TipRoute.parent lo true t))
      change x = y at root
      subst x
      exact congrArg₂ (VT.up y)
        (il left (g rs rt).2 (fun bs t => (f bs t).1))
        (ir right (f ls lt).2 (fun bs t => (g bs t).1))

/-- Read the usual opening of the represented tree. Extend the
candidate path by one bit to check that it ends at the same leaf. -/
def SameRoutes (c d : VT × VT) : Prop :=
  ∀ r < 412,
    let side := (route r).1
    let bs := (route r).2
    (if side then c.2 else c.1).path bs =
      (if side then d.2 else d.1).path (bs ++ [false])

theorem Roots.eq_iff_routes (a : Roots s c) (S : OpenScan) (t : Top2752 S.toScan) :
    c = S.chosen t.out ↔ (c.1.val,c.2.val) = S.pair t.out ∧ SameRoutes c (S.chosen t.out) := by
  rw [S.pair_chosen]
  constructor
  · rintro rfl
    refine ⟨rfl,?_⟩
    intro r hr
    have f := TipRoute.first hr
    cases e : (route r).1
    · simp [e] at f ⊢
      exact a.left.at_tip f
    · simp [e] at f ⊢
      exact a.right.at_tip f
  rintro ⟨values,checks⟩
  apply Prod.ext
  · apply a.left.eq_of_routes (congrArg Prod.fst values)
    intro bs path
    obtain ⟨r,hr,h,k⟩ := path.row (by decide)
    have f := checks r hr
    cases e : (route r).1 <;> simp [e,k] at h f
    exact f
  · apply a.right.eq_of_routes (congrArg Prod.snd values)
    intro bs path
    obtain ⟨r,hr,h,k⟩ := path.row (by decide)
    have f := checks r hr
    cases e : (route r).1 <;> simp [e,k] at h f
    exact f

#print axioms Original.at_tip
#print axioms Original.eq_of_routes
#print axioms Roots.eq_iff_routes
end Alias29.U2752.Signer.Scan.HT3.Opening
