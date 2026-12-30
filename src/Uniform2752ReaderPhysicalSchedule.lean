import Uniform2752ReaderPlaceLayers
import Uniform2752ReaderFixedFibre
import Uniform2752ReaderPhysicalCells
import Uniform2752RunDomain

/-! ReaderPlacementDesign2752 §4. Restrict all four layers to any
finite footprint containing the opponent's run domain. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Physical
open ShrincsGolf
open Alias29.U2754.Images Alias29.U2752.PacketClassifier
open Uniform2752.Reader.PlaceLayers Uniform2752.Reader.Schedule
open Uniform2752.Reuse.Mask
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000
attribute [local irreducible] classifyQuery Bank.book runDomain2752

theorem parsedK (k : PacketKind) : (clsK k).isSome = true → chainKind k := by
  cases k <;> simp [clsK, chainKind]

def actualUpper (keep : Query → Prop) : UpperSet where
  chain q := (cls q).isSome = true
  parsed q h := by
    unfold cls at h
    exact class_cell (q := q) (.inl (parsedK (classifyQuery q) h))
  keep := keep

variable (sk : SecretKey) (adv : Adversary Alias29.U2752.images2752.sizes)
    (D : Finset Query) (hd : runDomain2752 adv ⊆ D) (outside : Query → BitVec 256)

include hd in
theorem covered (q : Query) (k : ℕ) (h : (allSched sk).cls q = some k) : q ∈ D := by
  rw [allSched_cls] at h
  have e : (cls q).isSome = true := by rw [h]; rfl
  have one := ((actualUpper (fun _ => False)).parsed q e).1
  have b := Bank.included (q := q) one
  have run : q ∈ runDomain2752 adv := book_sub adv b
  exact hd run

theorem nonempty_schedule : 0 < (allSched sk).n := by
  rw [allSched_n]
  exact Nat.add_pos_right _ (show 0 < treesL 0 * perTree 0 by decide +kernel)

def finiteSchedule :=
  (allSched sk).restrict D outside (covered sk adv D hd) (nonempty_schedule sk)

theorem placed_extension (m : ℕ) (x : D → BitVec 256) :
    Sched.extend D outside ((finiteSchedule sk adv D hd outside).placeUpTo m x) =
      (allSched sk).placeUpTo m (Sched.extend D outside x) :=
  (allSched sk).extend_place D outside (covered sk adv D hd) (nonempty_schedule sk) m x

theorem placed_sum {β : Type} [AddCommMonoid β] (f : (D → BitVec 256) → β) :
    ∑ x, f ((finiteSchedule sk adv D hd outside).placeUpTo total x) = ∑ x, f x :=
  (finiteSchedule sk adv D hd outside).sum_placeUpTo total f

theorem placed_fibre (z : D → BitVec 256) {β : Type} [AddCommMonoid β]
    (f : (finiteSchedule sk adv D hd outside).Fibre z → β) :
    ∑ x, f ((finiteSchedule sk adv D hd outside).fibrePerm total z x) = ∑ x, f x :=
  (finiteSchedule sk adv D hd outside).fibre_sum total z f

end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Physical
