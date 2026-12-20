import Uniform2754IncompleteTerminalWitness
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
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
namespace Terminal
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000
variable {k : Fin 3} {B : ℕ} {r : Ticket} {b : Bucket n} {s : Finset (Fin n)}
variable {e : Shape n} {z : EndRow s}

def pullGuard {V : Finset (Fin n)} (sub : V ⊆ s) (z : EndRow s) :=
  (z none,fun i : V => z (some ⟨i.val,sub i.property⟩))

theorem attachGuard (lo : 36 ≤ B) (hi : B ≤ 44)
    (ok : needed B k r b s) (eq : e.1 = readBits r B (46-B))
    (cs : ∀ i : s, contact k B r (b i.val) (e.2 i.val))
    (zt : z none = GuardTile.digit r.2)
    (zh : ∀ i : s, z (some i) = GuardTile.digit (b i.val).2) :
    let F := newcomer k r b s
    let S := survivor k r b s
    ∃ d ∈ range (min S.card (4-F.card)+1), ∃ T ∈ S.powersetCard d,
      ∃ sub : T ∪ F ⊆ s, ∃ w ∈ group (T ∪ F) (isCenter T F),
        guardShape k r b T F w ∧ allBranches (T ∪ F) w (pullGuard sub z) ∧
        ∀ i ∈ F, e.2 i = reframe B e.1 (w.2 i) := by
  obtain ⟨T,inc,cap,g⟩ := chooseGuard lo ok
  have rank := card_le_card inc
  have sub : T ∪ newcomer k r b s ⊆ s :=
    union_subset (inc.trans (filter_subset _ _)) (filter_subset _ _)
  obtain ⟨w,c⟩ := shapeExists inc rfl
  refine ⟨T.card,mem_range.mpr (by omega),T,mem_powersetCard.mpr ⟨inc,rfl⟩,
    sub,w,c.mem,c,?_,?_⟩
  · intro d _
    have h := guardTiles (w:=fun i => w.2 i.val) g (fun i => c.2.1 i i.property) d
    simp only [pullGuard,zt,zh,c.1]
    exact h
  intro i m
  have off := c.2.2.2.1 i m
  exact reframeEq lo hi (cs ⟨i,(mem_filter.mp m).1⟩) eq
    (c.2.1 i (mem_union_right _ m)) off.1 off.2

#print axioms attachGuard
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
