import Uniform2754ChainRimWarmBoard
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.Temperature
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Pool Pool.BatchData Assignment
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 14000

variable {H : Type} [Fintype H] [DecidableEq H] {D : Type} [Fintype D]
    {r : H → Choice} {b : H → Run}

open Wide.History2754.Witness.Repeated


open Bands
variable {g : H → Status} {u : ℕ}



/-- The no-ticket branch uses the tighter age bound. -/
def Current := ∀ (v : Status) (u : ℕ) (flag : Bool),
  pairRate v u none none flag = Warm.basicWeight v 1 flag

theorem current : Current := by
  intro v u flag
  rfl

theorem activated (now : Current) {p : H → Run} (ok : Well 7 g) (hr : p ∈ Wide.available u 7 g) :
    IdleBound u g (Choice.plain ∘ p) b := by
  intro D _ _ d root score A Z h B x ne j hj
  let r := Choice.plain ∘ p
  let y := Assignment.pack B x
  have away := mem_compl.mp hj
  have off : ∀ i,(y.1 i).val ≠ j.val := fun i eq =>
    away (mem_union_left _ (mem_image.mpr ⟨i,mem_univ _,Subtype.ext eq⟩))
  have ff := offBoth (y:=y) (j:=j.val) off
  have l : j.val ∉ univ.image (back r b y) := by
    intro hit
    obtain ⟨i,_,e⟩ := mem_image.mp hit
    exact away (mem_union_right _ (mem_image.mpr ⟨i,mem_univ _,Subtype.ext e⟩))
  obtain ⟨he,hl⟩ := pairNE ne
  have eq : unitFee d root score A Z y u g j.val = Warm.basicWeight (status g r b j.val) 1 := by
    funext flag
    rw [factor,visitsNone _ _ j.val he ff.2,visitsNone _ _ j.val hl l,sum_singleton,sum_singleton]
    simp only [point,if_neg ff.1]
    exact now _ _ _
  rw [eq]
  exact quotedAt ok hr j
