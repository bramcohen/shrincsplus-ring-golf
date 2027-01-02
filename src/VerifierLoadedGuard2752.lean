import VerifierLoadedWords

/-! Follow the accepting parser, build the verifier rows and finish
the guard chain, all under the original answer function. -/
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

/-- The next instruction starts to read the sibling at row 45.
The state includes all the later path and layer inputs. -/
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

/-- The guard uses the last decoded digit plus 13 calls. The loader
and its digest add exactly one further block. -/
theorem to_sibling (kg sg : Image) (input : ShrincsGolf.Input size .verify) (h : Hash)
    (g : good (Locate.answer h input)) :
    let a : Accepted := ⟨Locate.answer h input,g⟩
    let z := initialState (submission kg sg image) .verify input
    ∀ w : Wire.Sig2752 (Descriptors.profileIndex a), Wire.unpack _ input.2.2 = some w →
      ∃ v i j, AtSibling z v input a w h ∧ i ≤ 62977 ∧ j ≤ 102592 ∧
        Forward.value a 46 + 14 ≤ 36 ∧
        ∀ fuel, evalWithAnswerFn h (Riscv.execute image (fuel+i) z) =
          (evalWithAnswerFn h (Riscv.execute image fuel v)).charge j (Forward.value a 46 + 14) := by
  intro a z w parsed
  obtain ⟨y,i,j,r,hi,hj,run⟩ := advance kg sg input h g w parsed
  have f := r.forward (Forward.Caps.initial kg sg input)
  have eq : Unary.digit y = Forward.value a 46 := f.digits 46 (by decide)
  have small := eq.trans_le f.last.2.1
  obtain ⟨t,v,k,guard,done,keep,_,hk,walk⟩ := Unary.from_ring r.pc small h
  have count : Unary.count y = Forward.value a 46 + 13 := congrArg (· + 13) eq
  have e : Unary.bonus y ≤ 1 := by unfold Unary.bonus; split <;> decide
  refine ⟨v,k+(27*Unary.count y+Unary.bonus y)+i,
    j+(k+(29*Unary.count y+Unary.bonus y)+130*Unary.count y),
    r.next f guard done keep,by omega,by omega,by omega,?_⟩
  intro fuel
  have full := run (fuel+(k+(27*Unary.count y+Unary.bonus y)))
  rw [walk.execute,Execution.charge_charge,
    show 1+Unary.count y = Forward.value a 46 + 14 by omega] at full
  rw [← Nat.add_assoc fuel _ i]
  exact full

end Alias29.U2752.Verifier.Unpack
