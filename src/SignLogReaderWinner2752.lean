import SignLogReaderCap2752

/-! Replay using only exclusions on the winning visit's actual log. -/
namespace Alias29.U2752.SignerLog.Reader.CapReplay
open ShrincsGolf OracleComp OracleSpec
open Alias29.Contest Alias29.Contest.SaltWire
open Uniform2752.Digest (Place Mark pick)
open Uniform2752.Loop (History)
open Uniform2752.GiveUp.Phys
open Uniform2752.GiveUp.Phys.LogCapPrefix
open Uniform2752.PhysSelect (addrEq)
open Uniform2754.Calls.Digest (Stage)
open Short2755.Primary.RootGame.Alias29.External.Projection (Dig Starts DigTab opening)
open _root_.Alias29.Digest (Answer)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

variable {Out : Type} (mark : Mark)
  (visit : Salt → BitVec 256 → Place → OracleComp HashSpec (Stage ⊕ Out))
  (m : Message) (base : Salt) (h : Hash) (fs : History Place)
  (keep : Place → Bool) (ans : Nat → Answer)
  (off : ∀ f ∈ fs, ∀ q, addrEq f.2 q f.1 → keep q = false)

def scanOf (off : ∀ f ∈ fs, ∀ q, addrEq f.2 q f.1 → keep q = false) :
    Scan Place (Set Place) where
  place i := pick mark (raw m base h i)
  answer := ans
  retained := keep
  address := address
  paid i l := ∃ p s, l = level s ∧ pick mark (raw m base h i) = some p ∧
    result visit m base h i p = .inl s ∧ (p,s) ∈ fs
  excluded := by
    rintro i u l hu ⟨p,s,rfl,hp,_,mem⟩ v same
    have e := Option.some.inj (hu.symm.trans hp)
    subst p
    apply off (u,s) mem v
    have own : v ∈ address (level s) v := by
      change addrEq (stage (level s)) v v
      cases s <;> rfl
    rw [← same] at own
    change addrEq (stage (level s)) v u at own
    rwa [show stage (level s) = s by cases s <;> rfl] at own

variable {mark visit m base h fs keep ans} {i j : Nat} {p : Place} {out : Out}
  {d : Dig} {r : Starts} {H : DigTab}

theorem Success.winner (a : Success mark visit m base h out i j fs p)
    (span : 2^25 ≤ d.T) (kept : keep p = true)
    (installed : ∀ n ≤ i, H (d.line (r m) n,m) =
      (scanOf mark visit m base h fs keep ans off).cell n) :
    Winner (scanOf mark visit m base h fs keep ans off) d r H m i := by
  refine ⟨lt_of_lt_of_le a.live.2 (le_trans (Nat.sub_le _ _) span),installed,?_,
    p,(selectPhys_some a.selected).1,kept⟩
  intro u hu q eq
  rcases a.pre.past u hu q eq with ⟨s,fail,mem⟩ | ⟨v,hv,b,s,pickB,fail,mem,same⟩
  · exact Or.inl ⟨level s,q,s,rfl,eq,fail,mem⟩
  exact Or.inr ⟨v,hv,b,level s,pickB,⟨b,s,rfl,pickB,fail,mem⟩,shared same⟩

#print axioms Success.winner
end
end Alias29.U2752.SignerLog.Reader.CapReplay
