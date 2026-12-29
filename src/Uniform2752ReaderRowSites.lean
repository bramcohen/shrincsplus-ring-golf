import Uniform2752ReaderSplitCells
import HonestSaltWire
import Alias29ColumnMessage

/-! The two fresh families are the tag-2 seed queries and the tag-3
message queries. They are disjoint even across different messages. -/
namespace Uniform2752.Reader.Cells
open ShrincsGolf ShrincsGolfCandidate.S2795.Wire
open Short2755.Primary.RootGame.Counter92 (Salt)
open Short2755.Primary.RootGame.Alias29.External.Projection (msg words msg_inj)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
set_option exponentiation.threshold 10000

def seedBlock (sk : SecretKey) (m : Message) : ℕ → BitVec 64
  | 0 => 2
  | 1 => sk.extractLsb' 0 64
  | 2 => sk.extractLsb' 64 64
  | 3 => m.extractLsb' 0 64
  | 4 => m.extractLsb' 64 64
  | 5 => m.extractLsb' 128 64
  | 6 => m.extractLsb' 192 64
  | _ => 0

def seedSite (sk : SecretKey) (m : Message) := mkQuery 1 (by decide) (seedBlock sk m)

theorem seed_wire (sk : SecretKey) (m : Message) (s : RiscvZkvm.Rv64.MachineState)
    (lo : s.getMem 0 = sk.extractLsb' 0 64) (hi : s.getMem 8 = sk.extractLsb' 64 64)
    (a : s.getMem 48 = m.extractLsb' 0 64) (b : s.getMem 56 = m.extractLsb' 64 64)
    (c : s.getMem 64 = m.extractLsb' 128 64) (d : s.getMem 72 = m.extractLsb' 192 64) :
    Alias29.Contest.SaltWire.seed s = seedSite sk m := by
  unfold Alias29.Contest.SaltWire.seed Alias29.Contest.SaltWire.block seedSite
  rw [lo, hi, a, b, c, d]
  rfl

theorem seed_inj (sk : SecretKey) : Function.Injective (seedSite sk) := by
  intro a b eq
  have same (i : ℕ) (hi : i < 8) : seedBlock sk a i = seedBlock sk b i := by
    have h := congrArg (fun q : Query => unpackWord q.2 i) eq
    simp only [seedSite, query_word 1 (by decide) _ hi] at h
    exact h
  have u := congrArg BitVec.toNat (same 3 (by decide))
  have v := congrArg BitVec.toNat (same 4 (by decide))
  have w := congrArg BitVec.toNat (same 5 (by decide))
  have x := congrArg BitVec.toNat (same 6 (by decide))
  simp only [seedBlock,BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow] at u v w x
  have := a.isLt
  have hb := b.isLt
  apply BitVec.eq_of_toNat_eq
  omega

theorem seed_not_msg (sk : SecretKey) (a b : Message) (r : Salt) : seedSite sk a ≠ msg r b := by
  intro eq
  have h := congrArg (fun q : Query => unpackWord q.2 0) eq
  simp only [seedSite, msg, query_word 1 (by decide) _ (by decide : 0 < 8)] at h
  exact (by decide : (2 : BitVec 64) ≠ 3) h

def location (sk : SecretKey) : Index → Query := Sum.elim (seedSite sk) (fun p => msg p.2 p.1)

theorem location_inj (sk : SecretKey) : Function.Injective (location sk) := by
  rintro (a | ⟨a,r⟩) (b | ⟨b,s⟩) h
  · exact congrArg Sum.inl (seed_inj sk h)
  · exact False.elim (seed_not_msg sk a b s h)
  · exact False.elim (seed_not_msg sk b a r h.symm)
  · have e := msg_inj (show msg r a = msg s b from h)
    exact congrArg Sum.inr (Prod.ext e.2 e.1)

def addresses (D : Finset Query) (sk : SecretKey) (cover : ∀ i, location sk i ∈ D) : Index ↪ ↥D :=
  ⟨fun i => ⟨location sk i,cover i⟩, fun _ _ e => location_inj sk (congrArg Subtype.val e)⟩

end
end Uniform2752.Reader.Cells
