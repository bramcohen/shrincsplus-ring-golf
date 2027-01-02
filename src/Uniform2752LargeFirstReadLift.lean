import Uniform2752LargeFirstReadRowLayout

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

abbrev Board (t : Timeline) (c : Change) (G F N : Type) (h : ℕ) :=
  Visits t c (Observations G F h) N

namespace Board
variable {G F H B N : Type} {t : Timeline} {c : Change} {h : ℕ}

def lift (a : G ↪ H) (b : F ↪ B) : Board t c G F N h ↪ Board t c H B N h where
  toFun := Sum.map (Sum.map a (Sum.map b id)) id
  inj' := by
    rintro (x|x) (y|y) eq
    · have hxy := Sum.inl.inj eq
      congr 1
      rcases x with x|x|x <;> rcases y with y|y|y <;>
        simp [Sum.map] at hxy ⊢ <;> exact hxy
    · contradiction
    · contradiction
    exact congrArg Sum.inr (Sum.inr.inj eq)

def mark (x : H) : Board t c H B N h := .inl (.inl x)
def paid (x : B) : Board t c H B N h := .inl (.inr (.inl x))
def sink : Fin h ⊕ Runs t c ⊕ N → Board t c H B N h :=
  Sum.elim (fun x => .inl (.inr (.inr x))) Sum.inr

theorem sink_inj : Function.Injective (sink (t := t) (c := c) (H := H) (B := B)
    (N := N) (h := h)) := by
  rintro (a|a) (b|b) e <;> simp [sink] at e ⊢ <;> exact e

variable [Fintype G] [Fintype F] [Fintype N]
    [DecidableEq H] [DecidableEq B] [DecidableEq N]

def sources (a : G ↪ H) (b : F ↪ B) : Finset (Board t c H B N h) :=
  univ.image (fun x => mark (a x)) ∪ univ.image (fun x => paid (b x))

def sinks : Finset (Board t c H B N h) := univ.image sink

theorem image_lift (a : G ↪ H) (b : F ↪ B) :
    (univ : Finset (Board t c G F N h)).image (lift a b) = sources a b ∪ sinks := by
  ext z
  rcases z with (x|y|g)|u <;>
    simp [lift,sources,sinks,mark,paid,sink,Sum.exists,Sum.map]

theorem separate (a : G ↪ H) (b : F ↪ B) :
    Disjoint (sources (t := t) (c := c) (N := N) (h := h) a b) sinks := by
  refine disjoint_left.mpr fun x hx hy => ?_
  obtain ⟨u,_,rfl⟩ := mem_image.mp hy
  cases u <;> simp [sources,sink,mark,paid] at hx

theorem tail (a : G ↪ H) (b : F ↪ B) (hide : G → Prop)
    (z : Observations G F h) (hz : z ∈ usable G F h hide) :
    lift a b (Sum.inl z : Board t c G F N h) ∈ sources a b := by
  rcases z with z|z|z
  · exact mem_union_left _ (mem_image_of_mem _ (mem_univ z))
  · exact mem_union_right _ (mem_image_of_mem _ (mem_univ z))
  · simp [usable] at hz

#print axioms image_lift
#print axioms separate
#print axioms tail
end Board
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
