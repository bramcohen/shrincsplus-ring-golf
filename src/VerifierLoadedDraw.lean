import VerifierLoadedRoot
import VerifierOwnerClimb
import VerifierPathRows

/-! The first HT0 draw receives the calculated ordered pair, the next
group's cursor and the preserved input and verifier data. -/
namespace Alias29.U2752.Verifier.LoadedPath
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

end Alias29.U2752.Verifier.LoadedPath
