import VerifierRootWordInputs

/-! The typed owner request and its reduced parent at the start
of the first path. All 36 stored path fields and moduli survive. -/
namespace Alias29.U2752.Verifier.RootWords
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.Digest (Accepted)
open Unary (Node)
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

open RingWalk (AtOwner)
attribute [local irreducible] payload

def answer (a : Accepted) (w : Wire.Sig2752 (Descriptors.profileIndex a)) (h : Hash) :=
  h (OwnerRoot.request (payload a w h))

structure AtPath (z t : MachineState) (input : ShrincsGolf.Input size .verify)
    (a : Accepted) (w : Wire.Sig2752 (Descriptors.profileIndex a)) (h : Hash) : Prop where
  pc : t.pc = 7464
  node : t.getReg .x21 ++ t.getReg .x20 = PathMerge.parent (answer a w h)
  amount : (t.getReg .x20).toNat + 2^64 * (t.getReg .x21).toNat =
    (PathMerge.parent (answer a w h)).toNat
  bound : (t.getReg .x20).toNat + 2^64 * (t.getReg .x21).toNat < 131 * 2^120
  index : t.getReg .x22 = BitVec.ofNat 64 (OwnerRoot.site a).val
  index_lt : (OwnerRoot.site a).val < 2^OwnerRoot.depth a
  ptr : t.getReg .x24 = Combine.slot 0x5000 0
  limit : t.getReg .x25 = BitVec.ofNat 64 (3 + Locate.profileOf a % 2 + Locate.profileOf a / 2)
  kind : t.getReg .x26 = 1536
  tree : t.getReg .x27 = BitVec.ofNat 64 (OwnerRoot.location a).val
  level : t.getReg .x28 = 0
  nonce : t.getReg .x30 = BitVec.ofNat 64 w.ringNonce.val <<< (32 : Nat)
  route : OwnerRoot.Route t a
  rows : ∀ i, i < 46 → Forward.Position a i (t.getMem (Forward.slot i))
  records : Unpack.Records t w
  inputs : readInputs .verify t = input
  bank : RankFront.Loaded t
  data : ∀ q : Word, base ≤ q.toNat → t.getMem q = z.getMem q
  metadata : ∃ u v, RingDigits.AtUnpack u v a ∧
    ∀ q : Word, 4192 ≤ q.toNat → q.toNat < 5184 → t.getMem q = v.getMem q

variable {z s t : MachineState} {input : ShrincsGolf.Input size .verify} {a : Accepted}
  {w : Wire.Sig2752 (Descriptors.profileIndex a)} {h : Hash}

theorem AtPath.reduced (p : AtPath z t input a w h) :
    let v := answer a w h
    (t.getReg .x20).toNat + 2^64 * (t.getReg .x21).toNat =
      (v.extractLsb' 0 120).toNat + ((v.extractLsb' 128 64).toNat % 131) * 2^120 :=
  p.amount.trans (PathMerge.parent_value _)

theorem retain (p : AtOwner z s input a w h) (r : OwnerRoot.Ready s t (answer a w h)) :
    AtPath z t input a w h := by
  obtain ⟨d,owner,limit,tree,small⟩ := r.route (route p)
  obtain ⟨val,upper⟩ := r.amount
  have same (q : Word) (hi : 4192 ≤ q.toNat) : t.getMem q = s.getMem q := r.mem _ (.inr hi)
  refine ⟨r.pc,r.node,val,upper,owner,small,r.ptr,limit,r.kind,tree,r.level,
    (r.regs _ (by decide)).trans p.stored.nonce,d,?_,
    p.records.keep (fun q lo _ => same q (by omega)),
    VerifyDigest.retain p.inputs (fun q _ hi => r.mem q (.inl (by omega))),
    p.bank.keep ?_,?_,?_⟩
  · intro i hi
    rw [same _ (by rw [Forward.slot_nat hi]; omega)]
    exact p.stored.rows i hi
  · intro q lo _
    exact same q (by unfold RankFront.start at lo; omega)
  · intro q lo
    exact (same q (by unfold base at lo; omega)).trans (p.data q lo)
  · obtain ⟨u,v,post,keep⟩ := p.metadata
    exact ⟨u,v,post,fun q lo hi => (same q lo).trans (keep q lo hi)⟩

/-- No separate bounds on the owner, position, or labels are required. -/
theorem execute (p : AtOwner z s input a w h) :
    ∃ t, AtPath z t input a w h ∧ OwnerRoot.Ready s t (answer a w h) ∧
      FixedSegment image h (Eq t) s 1 53 ∧
      ∀ fuel, evalWithAnswerFn h (Riscv.execute image (fuel+51) s) =
        (evalWithAnswerFn h (Riscv.execute image fuel t)).charge 183 1 := by
  obtain ⟨t,r,seg,run⟩ := OwnerRoot.execute h p.pc
  rw [(matches_root p).eq] at r
  exact ⟨t,retain p r,r,seg,run⟩

end Alias29.U2752.Verifier.RootWords
