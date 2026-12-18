import Alias29PinWideEnroll
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide
open Contacts Cover PhysicalRanks Finset Paired Paths _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 10000
variable {H X : Type} [Fintype H] [DecidableEq H] {p : X → Path} {S : H → Finset X}
    {w : Path} {R : Ranks H} {g : H → Status} {W : H → Bool → ℚ}



variable {u : ℕ} {key : X → Fin u} {U V Z L : Finset X} {v : Status} {M N A : ℚ}
def pairStatus (v : Status) (f o : Option Ticket) :=
  match f with
  | none => nameAfter v o
  | some _ => Status.pending
def pairWeight (v : Status) (u : ℕ) (f o : Option Ticket) :=
  match f,o with
  | none,_ => ticketQuote v u o
  | some t,none => t.fee 28 (t.rate u 7 v)
  | some t,some b => b.fee 32 (reused (28+t.d.val) t.j (t.rate u 7 v))
theorem double (hu : Width u) (hw : (w.site 0).val < u)
    (old : Paired.History p key w U 7 M v) (sv : V ⊆ U) (nv : V.Nonempty)
    (sz : Z ⊆ V) (nz : Z.Nonempty) (s : L ⊆ Z) {r b : Run}
    (mv : ∀ x ∈ V, Models (p x) w 28 r)
    (mz : ∀ x ∈ Z, Models (p x) w 32 b)
    (mid : Paired.History p key w V 8 A (v.after 7 (.plain r) true))
    (next : Paired.History p key w Z 9 N ((v.after 7 (.plain r) true).after 8 (.plain b) true))
    (f o : Option Ticket)
    (df : ∀ t,f=some t → r=.dark ∧ b=.dark)
    (dg : ∀ t,o=some t → b=.dark)
    (hf : ∀ t,f=some t → ∀ a ∈ L,t.keeps 28 (p a) w)
    (hg : ∀ t,o=some t → ∀ a ∈ L,t.keeps 32 (p a) w) :
    let v' := (v.after 7 (.plain r) true).after 8 (.plain b) true
    Port p key w L (pairStatus v' f o) (fun e => N*pairWeight v' u f o e) := by
  cases f with
  | none =>
    exact enroll hu hw mid sz nz s (r:=.plain b) (m:=true)
      (fun x hx => ⟨mz x hx,trivial⟩) next o dg hg
  | some t =>
    obtain ⟨rfl,rfl⟩ := df t rfl
    change Paired.History p key w V 8 A v at mid
    change Paired.History p key w Z 9 N v at next
    have before := darkOld old (sz.trans sv) nz (fun x hx => mv x (sz hx))
      (darkOld mid sz nz mz next)
    have n := (Nat.cast_nonneg _).trans (Paired.totalHistory hu hw before)
    have h := t.load hw before le_rfl (by decide) n s (hf t rfl)
    cases o with
    | none => exact t.port (s:=28) (by decide) h (hf t rfl)
    | some c =>
      have z := c.small
      have l := h.cross (k:=32+c.d.val) (r:=c.j) (J:=8) (n:=c.n)
        (by omega) (by omega) (by omega) (Subset.refl _) (hg c rfl)
      rw [show reused (4*7+t.d.val) t.j (N*t.rate u 7 v) =
        N*reused (28+t.d.val) t.j (t.rate u 7 v) by
          change reused (28+t.d.val) _ _ = _
          unfold reused;ring] at l
      exact c.port (s:=32) (by decide) l (hg c rfl)
#print axioms double
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide
