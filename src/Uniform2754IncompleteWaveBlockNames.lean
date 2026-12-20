import Uniform2754IncompleteWaveNamed
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace EarlyCut
open _root_.Uniform2754.IncompleteBlockFold
open _root_.Uniform2754.BlockFold (Vec)

abbrev BlockFee (n : ℕ) := Group → ℕ → Bool → ℕ → Mon → ℕ → ℕ → NameFee n

def eligible (D : WordBlock) (G : Group) (s : Cut) (a : ℕ) (v : Mon) (x y : ℕ) : Prop :=
  v.j + a ≤ D.cap ∧ v.l ≤ min G.hi (D.cap - a) ∧ s.k ≤ a ∧ x + y + v.j + a ≤ D.cap
    ∧ _root_.Uniform2754.IncompleteBlockFold.target D s.k a v x y 0 = s

def blockNames (D : WordBlock) (s : Cut) (S U : Finset (Fin n)) (P : BlockFee n) : ℚ≥0 :=
  (D.groups.map fun G =>
    ∑ a ∈ range (D.cap + 1), ∑ good : Bool, ∑ m ∈ range 16,
      ((G.mons good m a).map fun v =>
        ∑ x ∈ range (D.cap + 1), ∑ y ∈ range (D.cap + 1),
          if eligible D G s a v x y then namedSum S U a v x (P G a good m v x y)
          else 0).sum).sum

theorem blockNamesLe (D : WordBlock) (T : Vec Cut ℚ≥0)
    (s : Cut) (S U : Finset (Fin n)) (hs : S.card = s.a) (hu : U.card = s.u)
    (P : BlockFee n)
    (le : ∀ G ∈ D.groups, ∀ a ∈ range (D.cap+1), ∀ good : Bool, ∀ m ∈ range 16,
      ∀ v ∈ G.mons good m a, ∀ x ∈ range (D.cap+1), ∀ y ∈ range (D.cap+1),
        eligible D G s a v x y →
        ∀ E ∈ S.powersetCard v.e, ∀ F ∈ U.powersetCard (v.j-v.e),
        ∀ X ∈ (U \ F).powersetCard x, ∀ i ∈ range (a+1),
          P G a good m v x y E F X i ≤ limitFee D G T a s.k good m v x y i) :
    blockNames D s S U P ≤ orders s * stepBlock D T s := by
  unfold blockNames stepBlock
  rw [←List.sum_map_mul_left]
  refine List.sum_le_sum fun G hG => ?_
  unfold groupStep
  rw [mul_sum]
  refine sum_le_sum fun a ha => ?_
  rw [mul_sum]
  refine sum_le_sum fun good _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun m hm => ?_
  rw [←List.sum_map_mul_left]
  refine List.sum_le_sum fun v hv => ?_
  rw [mul_sum]
  refine sum_le_sum fun x hx => ?_
  rw [mul_sum]
  refine sum_le_sum fun y hy => ?_
  split
  next h =>
    have eh := h
    unfold eligible at eh
    rw [if_pos eh]
    exact namedLe D G T s S U hs hu a good m v x y h.2.2.2.2 _
      (le G hG a ha good m hm v hv x hx y hy h)
  exact zero_le

#print axioms blockNamesLe
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
