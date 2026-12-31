import Uniform2754HighSourceRollingHomogeneous
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam
open Finset Contacts Cover Batch Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
local instance eqProbeRollingSparse : DecidableEq Probe := Classical.typeDecidableEq Probe

theorem compactSupport {X : Type} [Fintype X] {d : X} {fire : X → Finset Probe}
    {p : X → ℚ} {S : Finset Probe} (sub : ∀ x,fire x ⊆ S)
    (ok : Signed.Good fire d S.card p) (n : ℕ) : Signed.Good fire d n p := by
  refine ⟨ok.1,?_⟩
  intro U _
  have r (x : X) : (∀ q ∈ U,q ∉ fire x) ↔ (∀ q ∈ U ∩ S,q ∉ fire x) :=
    ⟨fun h q m => h q (mem_inter.mp m).1,
     fun h q m a => h q (mem_inter.mpr ⟨m,sub x a⟩) a⟩
  simpa only [r] using ok.2 (U ∩ S) (card_le_card inter_subset_right)

theorem smallMenu (w : Path) (S : Finset Probe) (h : S.card≤37)
    {b M : ℚ} (low : 0 ≤ b) (fee : 256*b≤M) (n : ℕ) :
    Signed.Good (allFires w S) none n (table (entire w) 1033 M b) := by
  apply compactSupport (S:=S) (fun x => filter_subset _ _)
  apply signedOK (recordsFit w S) low
  have e : (S.card:ℚ)≤37 := by exact_mod_cast h
  exact le_trans (mul_le_mul_of_nonneg_right (by linarith : 32+6*(S.card:ℚ)≤256) low) fee

def sparseBits (t : ℕ) (a b : Bool) :=
  [a,b] ++ if t=43 then [] else false :: List.replicate (42-t) true
def sparseMenu : Finset Probe :=
  (univ.image Probe.last) ∪ (univ.image fun z : Fin 8 × Bool × Bool =>
    Probe.later (36+z.1.val) (sparseBits (36+z.1.val) z.2.1 z.2.2))

theorem sparseSize : sparseMenu.card≤37 := by
  apply le_trans (card_union_le _ _)
  apply le_trans (Nat.add_le_add card_image_le card_image_le)
  simp

theorem sparseReq : ∀ q ∈ sparseMenu,required q := by
  intro q h
  rcases mem_union.mp h with a|a
  · obtain ⟨j,_,rfl⟩ := mem_image.mp a;trivial
  obtain ⟨⟨i,a,b⟩,_,rfl⟩ := mem_image.mp a
  simp only [required,sparseBits]
  split <;> simp only [List.length_append,List.length_cons,List.length_nil,List.length_replicate] <;> omega
#print axioms smallMenu
#print axioms sparseReq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam
