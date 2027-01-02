import VerifierLoadedFuel
import VerifierOwnerMerge
import VerifierOwnerEntry2752
import VerifierRootWords2752
import VerifierOwnerClimb
import VerifierPathRows
namespace Alias29.U2752.Verifier.LoadedPath
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Uniform2752.Digest (Accepted good)
open Descriptors (profileIndex)
open PathBudget (repeats start)
set_option autoImplicit false
set_option maxRecDepth 13000
set_option maxHeartbeats 1400000

variable {z s : MachineState} {input : ShrincsGolf.Input size .verify} {h : Hash}
  {a : Accepted} {w : Wire.Sig2752 (profileIndex a)}

theorem loaded {k : Fin 4} {sig : Wire.Sig2752 k} (r : Unpack.Records s sig) :
    Parent.Loaded s sig := by
  intro i
  have := (Sibling.sizes k i).2
  refine ⟨(r.path i).1, ?_⟩
  rw [(r.path i).2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

def direction (a : Accepted) := BitVec.ofNat 64 (OwnerRoot.site a).val

theorem ready (r : RootWords.AtPath z s input a w h) :
    Parent.Ready s w (start (profileIndex a) 0) (repeats (profileIndex a) 0) ∧
    NodeAt s (start (profileIndex a) 0) (direction a) (OwnerRoot.location a).val
      (PathMerge.parent (RootWords.answer a w h)) := by
  refine ⟨⟨.inl r.pc, loaded r.records, r.ptr, PathBudget.room _ _, ?_⟩,
    ⟨r.amount, r.index, ?_, r.kind, ?_, ?_⟩⟩
  · rw [r.level, r.limit, show (0 : Word).toNat = 0 by rfl, Nat.zero_add,
      (length _).1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 3 + Locate.profileOf a % 2 +
        Locate.profileOf a / 2 < 2^64 by
          have b : Locate.profileOf a < 4 := (profileIndex a).isLt
          omega)]
    rfl
  · rw [direction, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact (OwnerRoot.site a).isLt
  · rw [r.tree, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  · rw [r.level]
    rfl

/-- The 545 calls up to the ordered labels and the single opening
are evaluated under one fixed function. The run retains the exact
instruction and ordinary-cycle counts for arbitrary remaining fuel. -/
theorem to_root (kg sg : Image) (input : ShrincsGolf.Input size .verify) (h : Hash)
    (g : good (Locate.answer h input)) :
    let a : Accepted := ⟨Locate.answer h input,g⟩
    let z := initialState (submission kg sg image) .verify input
    ∀ w : Wire.Sig2752 (profileIndex a), Wire.unpack _ input.2.2 = some w →
      ∃ s i c, RootWords.AtPath z s input a w h ∧ i ≤ 78577 ∧ c ≤ 114532 ∧
        Unary.Run h z s i c 546 := by
  intro a z w parsed
  obtain ⟨y,i,j,out,hi,hj,run⟩ := RingCost.from_loader kg sg input h g w parsed
  obtain ⟨s,root,_,_,openRun⟩ := RootWords.execute out
  obtain ⟨_,front⟩ := of_exact run
  obtain ⟨_,last⟩ := of_exact openRun
  exact ⟨s,_,_,root,by omega,by omega,front.trans last⟩
end
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752.Digest (Accepted)
open Descriptors (profileIndex)
open PathBudget (repeats Draw)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1300000

def labels (a : Accepted) (w : Wire.Sig2752 (profileIndex a)) (h : Hash) :=
  ordered h w (OwnerRoot.location a).val (direction a)
    (PathMerge.parent (RootWords.answer a w h))

structure AtDraw (z t : MachineState) (input : ShrincsGolf.Input size .verify)
    (a : Accepted) (w : Wire.Sig2752 (profileIndex a)) (h : Hash) : Prop where
  owner : ∃ s, RootWords.AtPath z s input a w h ∧ Draw w 0 s t
  pair : Order.PairAt t (labels a w h)
  pc : t.pc = 8188
  layer : (t.getReg .x23).toNat = 0
  control : t.getReg .x4 = Order.row 0
  ptr : t.getReg .x24 = PathBudget.cursor (profileIndex a) 1
  nonce : t.getReg .x30 = BitVec.ofNat 64 w.ringNonce.val <<< (32 : Nat)
  route : OwnerRoot.Route t a
  rows : ∀ i, i < 46 → Forward.Position a i (t.getMem (Forward.slot i))
  records : Unpack.Records t w
  inputs : readInputs .verify t = input
  bank : RankFront.Loaded t
  data : ∀ q : Word, base ≤ q.toNat → t.getMem q = z.getMem q
  metadata : ∃ u v, RingDigits.AtUnpack u v a ∧
    ∀ q : Word, 4192 ≤ q.toNat → q.toNat < 5184 → t.getMem q = v.getMem q

variable {z s t : MachineState} {input : ShrincsGolf.Input size .verify} {h : Hash}
  {a : Accepted} {w : Wire.Sig2752 (profileIndex a)}

theorem retain (p : RootWords.AtPath z s input a w h) (d : Draw w 0 s t)
    (pair : Order.PairAt t (labels a w h)) : AtDraw z t input a w h := by
  obtain ⟨pc,layer,ctrl,_,_,regs,mem⟩ := Parent.Drawn.frame d
  have same (q : Word) (hi : 4192 ≤ q.toNat) : t.getMem q = s.getMem q := mem _ (.inr hi)
  refine ⟨⟨s,p,d⟩, pair, pc, layer, ctrl, d.cursor_eq.1, (regs _ (by decide)).trans p.nonce,
    p.route.keep (fun q lo _ => same q (by omega)), ?_,
    p.records.keep (fun q lo _ => same q (by omega)),
    VerifyDigest.retain p.inputs (fun q _ hi => mem q (.inl (by omega))),
    p.bank.keep ?_, ?_, ?_⟩
  · intro i hi
    rw [same _ (by rw [Forward.slot_nat hi]; omega)]
    exact p.rows i hi
  · intro q lo _
    exact same q (by unfold RankFront.start at lo; omega)
  · intro q lo
    exact (same q (by unfold base at lo; omega)).trans (p.data q lo)
  · obtain ⟨u,v,post,keep⟩ := p.metadata
    exact ⟨u,v,post,fun q lo hi => (same q lo).trans (keep q lo hi)⟩

theorem AtDraw.constants {kg sg : Image}
    (d : AtDraw (initialState (submission kg sg image) .verify input) t input a w h)
    (l : Fin 4) : PathBudget.Row t l :=
  (PathBudget.initial kg sg input l).keep (fun q lo _ =>
    d.data q (Nat.le_trans (Nat.le_add_right base 0x2700) lo))

theorem owner (p : RootWords.AtPath z s input a w h) :
    let n := repeats (profileIndex a) 0
    ∃ t, AtDraw z t input a w h ∧
      Unary.Run h s t (instructions n (direction a)) (ordinary n (direction a)) n := by
  obtain ⟨r,node⟩ := ready p
  obtain ⟨t,d,pair,run⟩ := to_draw h p.pc node r
  exact ⟨t,retain p d pair,run⟩
end
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Uniform2752.Digest (Accepted good)
open Descriptors (profileIndex)
open PathBudget (repeats)
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1500000

def maxSteps (k : Fin 4) := 78577 + (62 * repeats k 0 + 27)
def maxOrdinary (k : Fin 4) := 114532 + PathBudget.ordinary k 0
def blocks (k : Fin 4) := 546 + repeats k 0

theorem prices : ∀ k : Fin 4,
    PathBudget.ordinary k 0 = 73 * repeats k 0 + 36 ∧
    maxSteps k ≤ 78914 ∧ maxOrdinary k ≤ 114933 ∧ blocks k ≤ 551 ∧
    (maxSteps k, maxOrdinary k, blocks k, maxOrdinary k + ORACLE_QUERY_RISCV_CYCLES * blocks k) =
      [(78790,114787,549,186157), (78852,114860,550,186360),
       (78852,114860,550,186360), (78914,114933,551,186563)].getD k.val (0,0,0,0) := by
  decide +kernel

/-- Successful parsing guarantees the first HT0 draw entry. No
additional condition on the owner siblings or the HASH replies is
required. Run.execute resumes with any remaining fuel. -/
theorem from_loader (kg sg : Image) (input : ShrincsGolf.Input size .verify) (h : Hash)
    (g : good (Locate.answer h input)) :
    let a : Accepted := ⟨Locate.answer h input,g⟩
    let k := profileIndex a
    let z := initialState (submission kg sg image) .verify input
    ∀ w : Wire.Sig2752 k, Wire.unpack k input.2.2 = some w →
      ∃ t i c, AtDraw z t input a w h ∧ i ≤ maxSteps k ∧ c ≤ maxOrdinary k ∧
        Unary.Run h z t i c (blocks k) := by
  intro a k z w parsed
  obtain ⟨s,i,c,root,hi,hc,front⟩ := to_root kg sg input h g w parsed
  obtain ⟨t,draw,tail⟩ := owner root
  have count := jumps_le (repeats k 0 + 1) (direction a)
  refine ⟨t,i + instructions (repeats k 0) (direction a),
    c + ordinary (repeats k 0) (direction a),draw,?_,?_,front.trans tail⟩
  · unfold instructions maxSteps
    omega
  · rw [ordinary,maxOrdinary,(prices k).1]
    omega

/-- At either early HALT, the failure status is already in x10.
The failed digest test stops at 4380 and a failed parse at 6492. -/
theorem halt (kg sg : Image) (input : ShrincsGolf.Input size .verify) (h : Hash)
    (bad : ∀ g : good (Locate.answer h input),
      Wire.unpack (profileIndex ⟨Locate.answer h input,g⟩) input.2.2 = none) :
    let z := initialState (submission kg sg image) .verify input
    ∃ (t : MachineState) (i j : ℕ), (t.pc = 4380 ∨ t.pc = 6492) ∧ t.getReg .x10 = 1 ∧
      i ≤ 61024 ∧ j ≤ 96019 ∧
      ∀ fuel, evalWithAnswerFn h (Riscv.execute image (fuel+i) z) = ⟨.failure,t,j,1⟩ := by
  by_cases g : good (Locate.answer h input)
  · obtain ⟨t,i,j,pc,status,hi,hj,run⟩ := Unpack.reject kg sg input h g (bad g)
    exact ⟨t,i,j,.inr pc,status,hi,hj,run⟩
  · obtain ⟨t,_,pc,status,run⟩ := Locate.halt kg sg input h g
    exact ⟨t,72,219,.inl pc,status,by decide,by decide,run⟩

def Ready (z : MachineState) (input : ShrincsGolf.Input size .verify) (h : Hash)
    (t : MachineState) : Prop :=
  ∃ (g : good (Locate.answer h input)) (w : Wire.Sig2752 (profileIndex ⟨Locate.answer h input,g⟩)),
    Wire.unpack _ input.2.2 = some w ∧ AtDraw z t input ⟨Locate.answer h input,g⟩ w h

/-- One composable fixed-HASH budget, including both failing arms.
Only a successful parse can invoke a continuation at PC 8188. -/
theorem all_inputs (kg sg : Image) (input : ShrincsGolf.Input size .verify) (h : Hash) :
    let z := initialState (submission kg sg image) .verify input
    FixedSegment image h (Ready z input h) z 551 114933 := by
  intro z
  by_cases bad : ∀ g : good (Locate.answer h input),
      Wire.unpack (profileIndex ⟨Locate.answer h input,g⟩) input.2.2 = none
  · obtain ⟨t,i,j,_,_,_,hj,run⟩ := halt kg sg input h bad
    have out := run 0
    rw [Nat.zero_add] at out
    have done := FixedSegment.of_finished (image := image) (h := h) (s := z) i
      (by rw [out]; change Exit.failure ≠ Exit.unfinished; decide)
    rw [out] at done
    exact (done.bind (final := Ready z input h) (b' := 0) (o' := 0)
      (fun _ no => no.elim)).weaken (by change 1 ≤ 551; decide)
        (by change j-130*1+0 ≤ 114933; omega)
  · obtain ⟨g,parsed⟩ := not_forall.mp bad
    obtain ⟨w,ok⟩ := Option.ne_none_iff_exists'.mp parsed
    obtain ⟨t,i,c,draw,_,hc,run⟩ := from_loader kg sg input h g w ok
    have bound := prices (profileIndex ⟨Locate.answer h input,g⟩)
    refine (run.segment.bind (b' := 0) (o' := 0) ?_).weaken bound.2.2.2.1
      (hc.trans bound.2.2.1)
    rintro _ rfl
    exact .next ⟨g,w,ok,draw⟩
end
end Alias29.U2752.Verifier.LoadedPath
