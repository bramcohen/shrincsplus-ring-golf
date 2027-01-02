import ReaderLinkProject2752

/-! ReaderLinkExposure2752. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.LinkReadout
open ShrincsGolf Finset
open Uniform2754.Menu (Answer)
open Short2755.Windows (floorQ)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 10000
set_option maxRecDepth 16000

variable {N : ℕ}

open _root_.Alias29.U2754.Images
open _root_.Alias29.U2752.PacketClassifier (classifyQuery)
open _root_.Alias29.U2752.Coupled (Cells)
open _root_.Uniform2752.Reader.PM
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Physical (treeKind class_cell upperTag)
namespace Exposure
variable {D : Finset Query} {M : ℕ} {B : Type}

abbrev Frame (B : Type) (D : Finset Query) := B × ↥(D.powerset) × Tab D

def hidden (D U : Finset Query) := D.filter fun q => q ∉ U ∧ treeKind (classifyQuery q)

theorem inside (D U : Finset Query) : hidden D U ⊆ D := filter_subset _ _

theorem selected (U : Finset Query) (q : Cells D) :
    (∃ c, treeCells (inside D U) c = q) ↔ q.val ∈ hidden D U := by
  constructor
  · rintro ⟨c,rfl⟩
    exact c.property
  · intro h
    exact ⟨⟨q.val,h⟩,Subtype.ext rfl⟩

def used (A : TableScan D M) (f : Tab D) :=
  D.filter fun q => ∃ i c, A.ask f i = some c ∧ c.val = q

def mask (U : Finset Query) (f : Tab D) : Tab D :=
  fun q => if q.val ∈ hidden D U then 0 else f q

theorem restore (U : Finset Query) (f : Tab D) :
    replaceAt (treeCells (inside D U)) (mask U f) (f ∘ treeCells (inside D U)) = f := by
  funext q
  by_cases h : ∃ c, treeCells (inside D U) c = q
  · obtain ⟨c,rfl⟩ := h
    rw [at_entry]
    rfl
  · simp only [replaceAt, dif_neg h, mask, if_neg (mt (selected U q).mpr h)]

variable (setup : B → TableScan D M)

def foot (A : TableScan D M) (f : Tab D) : ↥(D.powerset) :=
  ⟨used A f,mem_powerset.mpr (filter_subset _ _)⟩

def frame (b : B) (f : Tab D) : Frame B D :=
  let U := used (setup b) f
  (b,foot (setup b) f,mask U f)

theorem stable (b : B) (f g : Tab D)
    (same : ∀ q, (¬ ∃ c, treeCells (inside D (used (setup b) f)) c = q) → g q = f q) :
    frame setup b g = frame setup b f := by
  have eq : (setup b).ask f = (setup b).ask g := by
    funext i
    apply (setup b).stable
    intro j _ q hit
    symm
    apply same
    intro h
    exact (mem_filter.mp ((selected _ _).mp h)).2.1
      (mem_filter.mpr ⟨q.property,j,q,hit,rfl⟩)
  have hu : used (setup b) g = used (setup b) f := by
    unfold used
    rw [eq]
  have hf : foot (setup b) g = foot (setup b) f := Subtype.ext hu
  have hm : mask (used (setup b) f) g = mask (used (setup b) f) f := by
    funext q
    unfold mask
    split
    · rfl
    · rename_i h
      exact same q (mt (selected _ _).mp h)
  simp only [frame,hf,hu,hm]

variable (scan : Frame B D → TableScan D N) (rules : Frame B D → Records)

def profile : Profile B (Frame B D) D N where
  record := frame setup
  cells e := hidden D e.2.1.val
  inside e := inside D e.2.1.val
  tree _ _ h := (mem_filter.mp h).2.2
  trace e := (TableScan.project (inside D e.2.1.val) e.2.2 (scan e)).trace
  records := rules
  stable := by
    intro e b f g he
    subst e
    exact stable setup b f g

theorem first_at (b : B) (f : Tab D) (i : Fin N)
    (q : Cells (hidden D (used (setup b) f))) :
    let e := frame setup b f
    let H := profile setup scan rules
    (H.trace e).ask (f ∘ treeCells (H.inside e)) i = some q ↔
      (scan e).trace.ask f i = some (treeCells (H.inside e) q) :=
  TableScan.projected_first _ _ _ f (restore _ f) i q

#print axioms selected
#print axioms restore
#print axioms stable
#print axioms profile
#print axioms first_at
end Exposure
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.LinkReadout
