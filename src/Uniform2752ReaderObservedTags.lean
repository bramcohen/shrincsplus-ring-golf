import Uniform2752ReaderBranchSource
import Uniform2752ReaderBranchPresent

/-! Obtain tag presence and source compatibility without an
independent tag hypothesis. The observed branch retains its leaf. -/
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge
open Short2755 Short2755.Primary Short2755.Primary.RootGame
open Windows RateAudit Finset Counter92
open OracleComp OracleSpec OracleComp.EvalDist
open _root_.Alias29.U2754.Digest (Answer)
open Stopped Stopped.Reader Projection _root_.Alias29.TableRun
open Uniform2754.Compiler Uniform2754.Compiler.Tape
open _root_.Uniform2752.Machine.Completion (onePair)
open ShrincsGolfCandidate.CodeW
open scoped ENNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000
set_option synthInstance.maxHeartbeats 400000
set_option exponentiation.threshold 10000
open _root_.Uniform2752.Reader.Prep
open _root_.Uniform2752.Machine.Completion (jointSample massAt joint_atom_law)
open Strong2754.Fresh
open BranchDraw
open _root_.Uniform2752.Machine (Replica)
open _root_.Uniform2752.Machine.Completion (Augmented)

variable {K Z I J : Type} [Fintype Z] [DecidableEq K]
    (leaf : Leaves K Z) (eligible : K → Prop) (dec : Z → BitVec 256 → Option Answer)

theorem tag_origin (a : Branches leaf eligible dec) (b : (leaf.drawn eligible dec).B)
    (hit : liveTag leaf eligible dec a = some b) :
    leaf.key (fromLeaf leaf eligible dec a) = (leaf.drawn eligible dec).tagKey b := by
  rcases a with ⟨b',v⟩ | ⟨z,v⟩
  · have eq : b' = b := Option.some.inj hit
    subst b'
    rfl
  · cases hit

variable [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    (L : I × J → Type) [∀ i, Fintype (L i)] [∀ i, Nonempty (L i)]
    (loc : ∀ i j, L (i,j) → Z)
    (r : ∀ z, Replica (SF (dec z)))
    (s : ∀ t, Replica (BranchDraw.law leaf eligible dec t))
    (freq : ∀ z, Pr[= z | jointSample L loc] = ENNReal.ofReal (leaf.p z : ℝ))

include freq in
theorem observed_present (i : I) (j : J) (c : Population leaf eligible dec L r s (i,j))
    (good : eligible (leaf.key (loc i j c.1.1))) :
    liveTag leaf eligible dec (observation leaf eligible dec L loc r s i j c) ≠ none := by
  have h := (BranchDraw.counts leaf eligible dec L loc r s freq).2
  rw [← observation_leaf leaf eligible dec L loc r s i j c] at good
  obtain ⟨b,v,hb⟩ := present leaf eligible dec _ (observation leaf eligible dec L loc r s)
    h i j c good
  rw [hb]
  exact Option.some_ne_none _

omit [Fintype I] [Nonempty I] [Fintype J] [Nonempty J] [∀ i, Fintype (L i)] [∀ i, Nonempty (L i)] in
theorem observed_tag (i : I) (j : J) (c : Population leaf eligible dec L r s (i,j))
    (b : (leaf.drawn eligible dec).B)
    (hit : liveTag leaf eligible dec (observation leaf eligible dec L loc r s i j c) = some b) :
    leaf.key (loc i j c.1.1) = (leaf.drawn eligible dec).tagKey b := by
  rw [← observation_leaf leaf eligible dec L loc r s i j c]
  exact tag_origin leaf eligible dec _ b hit

variable {q : ℕ} (C : (I × Tape q) × J → Type) [∀ z, Fintype (C z)]
    (index : ∀ i d j, C ((i,d),j) ≃ Population leaf eligible dec L r s (i,j))

include freq in
theorem observed_joint (k : K) (b : (leaf.drawn eligible dec).B)
    (g : Game Answer) (v : ReaderAtom q) :
    let pop := Population leaf eligible dec L r s
    let obs := observation leaf eligible dec L loc r s
    castQ (onePair C (fun e j c =>
      leaf.key (loc e.1 j (index e.1 e.2 j c).1.1) = k ∧
      selectedTag leaf eligible dec pop obs C index e j c = some b ∧
      selectedAtom leaf eligible dec pop obs C index e j c = v)) ≤
      castQ (if (leaf.drawn eligible dec).tagKey b = k then (leaf.drawn eligible dec).w b else 0) *
        Pr[= v | atomLaw q g (decodeLaw (dec b.val.1))] :=
  branch_joint leaf eligible dec _ (observation leaf eligible dec L loc r s)
    (BranchDraw.counts leaf eligible dec L loc r s freq).1 C index
    (fun e j c => leaf.key (loc e.1 j (index e.1 e.2 j c).1.1))
    (fun e j c b => observed_tag leaf eligible dec L loc r s e.1 j (index e.1 e.2 j c) b)
    k b g v

end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge
