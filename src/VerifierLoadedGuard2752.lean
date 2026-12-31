import VerifierLoadedWords
namespace Alias29.U2752.Verifier.Unpack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.Digest (Accepted good)
open OracleComp
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1400000
attribute [local irreducible] Forward.item Forward.serial Unary.result guardResult
variable {z s t y v : MachineState} {input : ShrincsGolf.Input size .verify}
 {a : Accepted} {w : Wire.Sig2752 (Descriptors.profileIndex a)} {h : Hash}
structure AtSibling (z v : MachineState) (input : ShrincsGolf.Input size .verify)
  (a : Accepted) (w : Wire.Sig2752 (Descriptors.profileIndex a)) (h : Hash) : Prop where
 pc : v.pc = 7040
 ports : Unary.Ports v (tag a)
 result : Unary.Value v (guardResult a w.guard.val h)
 normal : v.getReg .x3 = 131
 limit : ∃ y, RingEntry z y input a w ∧ v.getReg .x24 = Forward.serial y + 8704
 row : v.getReg .x9 = 45
 pointer : v.getReg .x8 = Forward.slot 45
 sibling : v.getReg .x19 = 9664
 nonce : v.getReg .x30 = BitVec.ofNat 64 w.ringNonce.val <<< (32 : Nat)
 rows : ∀ i, i < 46 → Forward.Position a i (v.getMem (Forward.slot i))
 records : Records v w
 inputs : readInputs .verify v = input
 bank : RankFront.Loaded v
 data : ∀ p : Word, base ≤ p.toNat → v.getMem p = z.getMem p
 metadata : ∃ u s, RingDigits.AtUnpack u s a ∧
  ∀ p : Word, 4192 ≤ p.toNat → p.toNat < 5184 → v.getMem p = s.getMem p
theorem RingEntry.next (r : RingEntry z y input a w) (p : Forward.Inputs y a)
  (g : Forward.Guard y t) (d : Unary.Done h y v) (k : Unary.Keep t v) :
  AtSibling z v input a w h := by
 have same (q : Word) (hi : 5552 ≤ q.toNat) : v.getMem q = y.getMem q :=
  Unary.outside g k q (by omega) (.inr hi)
 have nonce : y.getMem 0x3120 = BitVec.ofNat 64 w.ringNonce.val := by
  rw [← r.records.fixed.ring,BitVec.ofNat_toNat]; rfl
 refine ⟨d.pc, r.header ▸ d.ports, r.result p h ▸ d.node, d.normal,
  ⟨y,r,d.limit⟩,
  (k.regs _ (by decide)).trans g.row,
  (k.regs _ (by decide)).trans g.pointer,
  (k.regs _ (by decide)).trans g.sibling, ?_, ?_,
  r.records.keep (fun q lo _ => same q (by omega)),
  VerifyDigest.retain r.inputs (fun q _ hi => Unary.outside g k q (by omega) (by omega)),
  r.bank.keep ?_, ?_, ?_⟩
 · rw [k.regs _ (by decide),g.nonce,nonce]
 · intro i hi
   rw [Unary.saved g k i hi]
   rw [← g.saved i hi]
   exact g.position p hi
 · intro q lo _
   exact same q (by unfold RankFront.start at lo; omega)
 · intro q lo
   exact (same q (by unfold base at lo; omega)).trans (r.data q lo)
 · obtain ⟨u,s,post,keep⟩ := r.ring
   refine ⟨u,s,post,fun q lo hi => ?_⟩
   exact (Unary.outside g k q (.inr lo) (.inl hi)).trans (keep q (by omega))
#print axioms RingEntry.next
end Alias29.U2752.Verifier.Unpack
