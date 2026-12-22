import Uniform2754ChainRepairSource
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000

namespace Coins.Density
variable {s : ℕ}

/-- Coordinates that remain observable at the cut. The tape is stored
in reverse order, so the low indices survive. -/
abbrev Key (s : ℕ) := Site × (Fin (46-s) → Bool)

def key (s : ℕ) (x : Seed) : Key s :=
  ((play x).site s,fun i => x.2 ⟨i.val,by omega⟩)

def history (h : s ≤ 46) (x : Seed) : Fin s → Bool :=
  fun i => x.2 ⟨46-s+i.val,by omega⟩

def assemble (z : Key s) (a : Fin s → Bool) : Tape := fun i =>
  if e : i.val < 46-s then z.2 ⟨i.val,e⟩ else a ⟨i.val-(46-s),by omega⟩

def restore (z : Key s) (a : Fin s → Bool) : Seed :=
  (backward (assemble z a) s z.1,assemble z a)

theorem keyRestore (z : Key s) (a : Fin s → Bool) : key s (restore z a) = z := by
  refine Prod.ext (right _ _ _) ?_
  funext i
  change assemble z a ⟨i.val,_⟩ = z.2 i
  simp only [assemble,dif_pos i.isLt]

theorem historyRestore (h : s ≤ 46) (z : Key s) (a : Fin s → Bool) :
    history h (restore z a) = a := by
  funext i
  simp only [history,restore,assemble,dif_neg (by omega : ¬ 46-s+i.val < 46-s),
    Nat.add_sub_cancel_left]

theorem restoreKey (h : s ≤ 46) (x : Seed) : restore (key s x) (history h x) = x := by
  have e : assemble (key s x) (history h x) = x.2 := by
    funext i
    unfold assemble
    split
    · rfl
    unfold history
    exact congrArg x.2 (Fin.ext (by dsimp;omega))
  unfold restore
  rw [e]
  refine Prod.ext ((travel x.2 s).1 ?_) rfl
  exact right _ _ _

def fiber (S : Finset Seed) (z : Key s) := S.filter fun x => key s x = z

theorem fullFiber (h : s ≤ 46) (z : Key s) : (fiber univ z).card = 2^s := by
  have eq : fiber univ z = univ.image (restore z) := by
    ext x
    simp only [fiber,mem_filter,mem_univ,true_and,mem_image]
    constructor
    · rintro rfl
      exact ⟨_,restoreKey h x⟩
    rintro ⟨a,rfl⟩
    exact keyRestore _ _
  rw [eq,card_image_of_injective _ (Function.LeftInverse.injective (historyRestore h z))]
  simp

#print axioms fullFiber
end Coins.Density
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
