import Uniform2754OutsideTripleHistoricalFresh
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Historical
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 15000

variable {j n t : ℕ} {k : Fin 3} {r : Ticket} {a : Bucket n} {v : Names n}

/-- The replacement acts on one entire ordinary word. -/
def move (j : ℕ) (v : Names n) (u : Fin n → ℕ → ℕ) (spare : Vector11)
    (i : Fin n) (t : ℕ) :=
  if i = v.2 2 ∧ t/4 = moment j v/4 then Paths.ordinary spare t else u i t

theorem untouched (h : pins j k a r v)
    (ok : t < moment j v ∨
      moment j v < t ∧ Physical.bit j k r v.1 (fun i => a (v.2 i)) = false)
    (u : Fin n → ℕ → ℕ) (w : ℕ → ℕ) (spare : Vector11) :
    GoodSend (Event.tapes k a) (Event.path k r) (move j v u spare) w t ↔
    GoodSend (Event.tapes k a) (Event.path k r) u w t := by
  unfold GoodSend
  apply exists_congr
  intro i
  apply and_congr_right
  intro active
  unfold move
  split
  · rename_i cut
    obtain ⟨rfl',same⟩ := cut
    subst i
    rcases ok with e|⟨e,b⟩
    · exact (prior h e (by omega) _ _ active).elim
    exact (later h b e (by omega) _ _ active).elim
  rfl

theorem prefixDirect (h : pins j k a r v) (hi : t ≤ j)
    (u : Fin n → ℕ → ℕ) (w : ℕ → ℕ) (spare : Vector11) :
    Direct (Event.tapes k a) (Event.path k r) (move j v u spare) w t ↔
    Direct (Event.tapes k a) (Event.path k r) u w t :=
  or_congr Iff.rfl (untouched h (.inl (by unfold moment;omega)) u w spare)

theorem sendSite (h : pins j k a r v)
    (out : Physical.bit j k r v.1 (fun i => a (v.2 i)) = false) :
    step ((Event.tapes k a).pos (v.2 2) (moment j v))
         (!((Event.tapes k a).dir (v.2 2) (moment j v))) =
    Physical.shared j k r v.1 := by
  have z := congrArg (firstFrame k r j).turnBit out
  unfold Physical.bit at z
  rw [unturn] at z
  have y : (!((Event.tapes k a).dir (v.2 2) (moment j v))) =
      (firstFrame k r j).turnBit true := by
    change (!((Event.path k (a (v.2 2))).dir (j+1+near v.1))) = _
    rw [z]
    cases e : (firstFrame k r j).reverse <;> simp [FrameOf.turnBit,e]
  rw [y]
  exact sharedNear h.2.2.2.2.2 Physical.edge_site

/-- At the outward seam the old rank comparison is precisely the comparison
of the transferred word from the synthetic site. -/
theorem movedSend (h : pins j k a r v)
    (out : Physical.bit j k r v.1 (fun i => a (v.2 i)) = false)
    (u : Fin n → ℕ → ℕ) (w : ℕ → ℕ) :
    (step ((Event.tapes k a).pos (v.2 2) (moment j v))
       (!((Event.tapes k a).dir (v.2 2) (moment j v))) = Sibling (Event.path k r) (moment j v) ∧
      w (moment j v) ≤ u (v.2 2) (moment j v)) ↔
    (step (Physical.edge j k r v.1) ((firstFrame k r j).turnBit false) =
       Sibling (Event.path k r) (moment j v) ∧
      w (moment j v) ≤ u (v.2 2) (moment j v)) := by
  rw [sendSite h out]
  rfl

#print axioms untouched
#print axioms prefixDirect
#print axioms movedSend
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Historical
