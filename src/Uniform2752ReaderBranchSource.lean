import Uniform2752ReaderBranchCount
import Uniform2752ReaderKeySlice
import Uniform2752ReaderJointAtom
import Uniform2754StatusKeyed

/-! Use exactly the same live count for the installed and normalized
reader marginals. A tag identifies its key, starts and option law. -/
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
open Uniform2754.Compiler.Tape.Outer.Joint.Services.StatusClasses (probOutput_tab)

theorem uniform_starts (g : Game Answer) (r : Starts) :
    Pr[= r | Counter92.uniform Starts] =
      Pr[= r | tab (fun _ : ShrincsGolf.Message => (config g).r0Dist)] := by
  rw [show (config g).r0Dist = ($ᵗ Salt : ProbComp Salt) from rfl, probOutput_tab,
    Counter92.uniform, @probOutput_uniformSample Starts (SampleableType.ofFintype _)]
  simp only [probOutput_uniformSample, prod_const, card_univ, Starts, Fintype.card_fun,
    Nat.cast_pow, ENNReal.inv_pow]

variable {K Z I J : Type} [Fintype Z] [DecidableEq K]
    (leaf : Leaves K Z) (eligible : K → Prop) (dec : Z → BitVec 256 → Option Answer)

def liveTag : Branches leaf eligible dec → Option (leaf.drawn eligible dec).B :=
  Sum.elim (fun v => some v.1) (fun _ => none)

def liveObs : Branches leaf eligible dec → Starts × DigTab :=
  Sum.elim Prod.snd (fun v => (v.2.1, fun _ => none))

variable [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    (L : I × J → Type) [∀ i, Fintype (L i)] [∀ i, Nonempty (L i)]
    (branch : ∀ i j, L (i,j) → Branches leaf eligible dec)
    (live : LiveCount leaf eligible dec (jointSample L branch))

include live in
theorem source_count (b : (leaf.drawn eligible dec).B) (g : Game Answer)
    (r : Starts) (H : DigTab) :
    castQ (onePair L (fun i j c =>
      liveTag leaf eligible dec (branch i j c) = some b ∧
      liveObs leaf eligible dec (branch i j c) = (r,H))) =
      castQ ((leaf.drawn eligible dec).w b) *
        (Pr[= r | tab (fun _ : ShrincsGolf.Message => (config g).r0Dist)] *
          Pr[= H | ST (dec b.val.1)]) := by
  have eq := live b r H
  rw [joint_atom_law, uniform_starts g] at eq
  refine Eq.trans ?_ eq
  unfold castQ
  refine congrArg (fun x : ℚ => ENNReal.ofReal (x : ℝ)) ?_
  refine umean_congr fun j => umean_congr fun i => umean_congr fun c => ?_
  rcases h : branch i j c with ⟨b',r',H'⟩ | ⟨z,r',h'⟩ <;> simp [liveTag, liveObs, h]

variable {q : ℕ} (C : (I × Tape q) × J → Type) [∀ z, Fintype (C z)]
    (index : ∀ i d j, C ((i,d),j) ≃ L (i,j))

def selectedTag (e : I × Tape q) (j : J) (c : C (e,j)) :=
  liveTag leaf eligible dec (branch e.1 j (index e.1 e.2 j c))

def selectedAtom (e : I × Tape q) (j : J) (c : C (e,j)) : ReaderAtom q :=
  let z := liveObs leaf eligible dec (branch e.1 j (index e.1 e.2 j c))
  (z.1,z.2,e.2)

include live in
theorem branch_joint (key : ∀ e j, C (e,j) → K)
    (respects : ∀ e j c b, selectedTag leaf eligible dec L branch C index e j c = some b →
      key e j c = (leaf.drawn eligible dec).tagKey b)
    (k : K) (b : (leaf.drawn eligible dec).B) (g : Game Answer) (v : ReaderAtom q) :
    castQ (onePair C (fun e j c =>
      key e j c = k ∧ selectedTag leaf eligible dec L branch C index e j c = some b ∧
      selectedAtom leaf eligible dec L branch C index e j c = v)) ≤
      castQ (if (leaf.drawn eligible dec).tagKey b = k then (leaf.drawn eligible dec).w b else 0) *
        Pr[= v | atomLaw q g (decodeLaw (dec b.val.1))] :=
  joint_atom C L index key (selectedTag leaf eligible dec L branch C index)
    (selectedAtom leaf eligible dec L branch C index)
    (fun i j c => liveTag leaf eligible dec (branch i j c))
    (fun i j c => liveObs leaf eligible dec (branch i j c))
    (leaf.drawn eligible dec).tagKey (leaf.drawn eligible dec).w respects
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) k b g (decodeLaw (dec b.val.1))
    (fun r H => (source_count leaf eligible dec L branch live b g r H).le) v

end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge
