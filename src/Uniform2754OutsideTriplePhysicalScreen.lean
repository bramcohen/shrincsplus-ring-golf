import Uniform2754OutsideTriplePhysicalBranch
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Physical
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
variable {j n d : ℕ} {k i : Fin 3} {r x : Ticket} {a : Bucket n} {v : Names n}

theorem directInward (h : pins j k a r v) (lo : 3 ≤ d) (hi : d ≤ 8)
    (direct : directBit k r (a (v.2 i)) (j+d)) : Inward j k a r v i := by
  rcases direct with ⟨_,e⟩|⟨_,e,_⟩
  · change (Event.path k (a (v.2 i))).site (j+d+1) = Sibling _ _ at e
    rw [show j+d+1=j+1+d by omega] at e
    refine ((earlyPair (i:=i) h (siblingInside (d:=d) (by omega)) (by omega)
      (by omega) (by omega) false).mp ?_).1
    rw [e];exact pairStep ..
  have t : Inside (firstFrame k r j) (d-1) ((Event.path k r).site (j+1+(d-1))) :=
    cone (anchor k r j) _
  rw [show j+1+(d-1)=j+d by omega] at t
  refine ((earlyPair (i:=i) h t (by omega) (by omega) (by omega)
    (!(Event.path k r).dir (j+d))).mp ?_).1
  rw [show j+1+(d-1)=j+d by omega]
  change step ((Event.path k (a (v.2 i))).site (j+d))
      (!((Event.path k (a (v.2 i))).dir (j+d))) = Sibling _ _ at e
  rw [Sibling] at e
  rw [←e]
  exact pairStep ..

theorem restoreBranch (pre post : List Bool) (t : ℕ) (z : Site)
    (e : visitsBranch (Event.path k x) pre t z ∨
      branchHit (solo k x) () post (t+pre.length) (descend pre z)) :
    branchHit (solo k x) () (pre++post) t z := by
  induction pre generalizing t z with
  | nil => simpa only [visitsBranch,false_or,List.length_nil,Nat.add_zero,descend,List.nil_append] using e
  | cons b bs ih =>
    rw [List.cons_append,branchHit]
    rw [visitsBranch,descend,List.length_cons,show t+(bs.length+1)=t+1+bs.length by omega] at e
    rcases e with (e|e)|e
    · left
      change Pair ((Event.path k x).site t) _
      rw [e]
      exact pairStep ..
    · exact Or.inr (ih _ _ (Or.inl e))
    exact Or.inr (ih _ _ (Or.inr e))

def active (j : ℕ) (k : Fin 3) (r : Ticket) (s i : Fin 3) (x : Ticket) :=
  i=2 ∧ (firstFrame k r j).turnBit ((Event.path k x).dir (j+1+near s)) = true

theorem active_iff : active j k r v.1 i (a (v.2 i)) ↔ Inward j k a r v i := by
  by_cases e : i=2
  · subst i; rfl
  simp [active,Inward,e]

def selected (j : ℕ) (k : Fin 3) (r : Ticket) (s i : Fin 3) (x : Ticket)
    (d : ℕ) (ys : List Bool) :=
  let z := Sibling (Event.path k r) (j+d)
  let pre := ys.take (9-d)
  let post := ys.drop (9-d)
  (active j k r s i x ∧
    (directBit k r x (j+d) ∨ visitsBranch (Event.path k x) pre (j+1+d) z)) ∨
    branchHit (solo k x) () post (j+1+d+pre.length) (descend pre z)

theorem selected_sound {s : Fin 3} {ys : List Bool}
    (e : selected j k r s i x d ys) :
    directBit k r x (j+d) ∨ branchHit (solo k x) () ys (j+d+1) (Sibling (Event.path k r) (j+d)) := by
  rw [show j+d+1=j+1+d by omega]
  have f := restoreBranch (k:=k) (x:=x) (ys.take (9-d)) (ys.drop (9-d)) (j+1+d)
    (Sibling (Event.path k r) (j+d))
  rw [List.take_append_drop] at f
  rcases e with ⟨_,e|e⟩|e
  · exact Or.inl e
  · exact Or.inr (f (Or.inl e))
  exact Or.inr (f (Or.inr e))

theorem selected_complete (h : pins j k a r v) (lo : 3 ≤ d) (hi : d ≤ 8)
    {ys : List Bool} (e : directBit k r (a (v.2 i)) (j+d) ∨
      branchHit (solo k (a (v.2 i))) () ys (j+d+1) (Sibling (Event.path k r) (j+d))) :
    selected j k r v.1 i (a (v.2 i)) d ys := by
  have z := siblingBranch (i:=i) h (ys.take (9-d)) (ys.drop (9-d))
    (by omega : 2 ≤ d) (by rw [List.length_take];omega)
  rw [List.take_append_drop] at z
  rw [show j+d+1=j+1+d by omega] at e
  rcases e with e|e
  · exact Or.inl ⟨active_iff.mpr (directInward h lo hi e),Or.inl e⟩
  rcases z.mp e with ⟨u,b⟩|later
  · exact Or.inl ⟨active_iff.mpr u,Or.inr b⟩
  exact Or.inr later

#print axioms directInward
#print axioms selected_sound
#print axioms selected_complete
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Physical
