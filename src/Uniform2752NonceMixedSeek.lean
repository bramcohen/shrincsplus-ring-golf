import Uniform2752NonceIsolatedStart
import SignLogA5Base2752

/-! Initial inventory at the synthetic seek. See NonceMixedSeek2752. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Alias29.U2752.LogCap (HasCounts)
open Attached.Route (height)
open Uniform2752.Digest (Place)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2500000

structure LocalSeek (p : Place) (y : ℕ) (b : MachineState) : Prop where
  start : ∃ S, SearchStart (height p) S b
  pos : OfferAt p b
  target : (b.getMem 0x18f0).toNat = y
  fresh : FreshCounters b
  counts : HasCounts b
  headers : Stores.Owner.LogRows.JoinHeaders.Installed (height p) b
  zeros : ∀ i, i < 8 * (height p).count →
    Signer.MenuChain.load b (Row2.dst .labels i) =
      Signer.MenuChain.zero

theorem localStart (p : Place) (y : ℕ) (hy : y < 2^64)
    (input : ShrincsGolf.Input legacy2752.sizes .sign) :
    ∃ b, LocalSeek p y b ∧ Stores.Menu.High (initialState legacy2752 .sign input) b ∧
      b.getMem 5120 = 0 := by
  obtain ⟨s,b,start,pos,target,tab,fresh,hdr,high,zero,word⟩ := isolatedStart p y hy input
  refine ⟨b,⟨⟨s,start⟩,pos,target,fresh,tab,hdr,?_⟩,high,word⟩
  intro i hi
  have cap : (height p).count ≤ 64 := by cases height p <;> decide
  have lane (k : Word) (hk : Row2.Lane k) : b.getMem (Row2.dst .labels i+k) = 0 := by
    have eq := Row2.dst_nat (m := .labels) (i := i) (by omega) hk
    change (Row2.dst .labels i+k).toNat = 0x44000 + 32*i + k.toNat at eq
    have := hk.bounds
    exact zero _ (by omega) (by omega)
  have first : b.getMem (Row2.dst .labels i) = 0 := by simpa using lane 0 (.inl rfl)
  unfold Signer.MenuChain.load Signer.MenuChain.zero
  rw [first,lane 8 (.inr (.inl rfl)),lane 16 (.inr (.inr rfl))]

variable {x : Paid} {d w u s a b b₀ : MachineState} {y : ℕ}
    (f : Front x d w y u s a b₀) (r : LocalSeek x.p y b)
include f r

theorem mixedOffer : OfferBase a b := by
  refine ⟨BitVec.eq_of_toNat_eq (r.pos.tag.trans f.offers.1.tag.symm),
    BitVec.eq_of_toNat_eq (r.pos.pos.trans f.offers.1.pos.symm),?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [f.pair.first.ready.saved 0x18f0 (by decide) (by decide) (by decide)]
  exact r.target.trans f.target.symm

theorem mixedInitial : InitialPair (height x.p) a b :=
  f.pair.first.pair r.start.choose_spec (mixedOffer f r).pos

theorem mixedHeld : Held a b a b :=
  ⟨fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,
    f.tables.1,r.counts,r.fresh.1.trans f.fresh.1.1.symm,
    r.fresh.2.trans f.fresh.1.2.symm,f.held.small,rfl,rfl⟩

theorem mixedDescriptors : Live.Descriptors (height x.p) x.p a b :=
  ⟨Live.firstFixed f.pair.first f.headers.1 f.offers.1,
    Live.firstFixed r.start.choose_spec r.headers r.pos,
    fun i lo hi => congrArg BitVec.toNat ((mixedInitial f r).limits i lo hi),
    Live.rootAt f.pair.first,(mixedInitial f r).divisors⟩

theorem mixedReady : Vacant (height x.p) b ∧ Live.Control x b :=
  ⟨vacant r.start.choose_spec (fun j lo hi => ((mixedInitial f r).cursors j lo hi).2),
    Live.startControl r.start.choose_spec⟩

#print axioms localStart
#print axioms mixedOffer
#print axioms mixedInitial
#print axioms mixedHeld
#print axioms mixedDescriptors
#print axioms mixedReady
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
