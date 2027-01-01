import Uniform2752NonceInactiveVector

/-! Choose a realizing signer snapshot from the presecret vector at each place. See NonceCount2752.md. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
set_option exponentiation.threshold 5000


open ShrincsGolf _root_.Alias29.U2754.Images
open Uniform2752.Reader.PM
open Uniform2754.Calls.Wire (Ring)
open Short2755.Primary.RootGame.FitsCert (P)
attribute [local irreducible] Bank.book
open Uniform2754.Calls.Wire (Label widen unary half)
open Physical (packed owners owner_cases)
open MenuRisk (Width)

open _root_.Alias29.U2752.Signer.MenuChain (Triple unpack absorb)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Cache (Fill)
open _root_.Alias29.Images.FieldTree (or57')


open Physical (Slot position_inj)
open Installed.Supplier (Cache)

abbrev Vectors := ∀ p : P, Width.Labels (width p) Alphabet
abbrev Reading (p : P) := SecretKey × Hash × Snapshot p

namespace Vectors
variable (L : Vectors) (p : P)

def matchesAt (a : Reading p) : Prop :=
  a.2.2.Realized a.1 a.2.1 ∧ vectorAt p (physicalZeros a.1 a.2.1 p) a.2.1 = L p

def success := ∃ a, matchesAt L p a

def observe (s : Slot) : List Lab :=
  if e : success L p then
    let a := e.choose
    ((a.2.2.block True (fun _ _ => none)).observe a.2.1 s).1
  else []

def lookup (s : Slot) : List Lab :=
  if e : ∃ z : P, s.p = widen (packed z) then observe L e.choose s else []

theorem lookupAt (s : Slot) (pos : s.p = widen (packed p)) :
    lookup L s = observe L p s := by
  have e : ∃ z : P, s.p = widen (packed z) := ⟨p,pos⟩
  have eq : e.choose = p := position_inj (e.choose_spec.symm.trans pos)
  rw [lookup,dif_pos e,eq]

def Uses (c : Cache) : Prop :=
  (∀ p, c.success p ↔ success L p) ∧ ∀ s, c.labels s = lookup L s

theorem atOffer {sk : SecretKey} {q : Hash} (out : Offered sk q p)
    (eq : vectorAt p (physicalZeros sk q p) q = L p) : success L p := by
  obtain ⟨r,real⟩ := snapshotOfOffer out
  exact ⟨(sk,q,r),real,eq⟩

theorem extract {c : Cache} (use : Uses L c) (yes : success L p) :
    Extracts c p (L p) := by
  let a : Reading p := yes.choose
  let g := a.2.1
  let r := a.2.2
  have real : r.Realized a.1 g := yes.choose_spec.1
  have eq : vectorAt p (physicalZeros a.1 g p) g = L p := yes.choose_spec.2
  have slots : FilledSlots g (physicalZeros a.1 g p) c := by
    intro s pos _
    rw [use.2,lookupAt L p s pos,observe,dif_pos yes]
    change ((r.block True (fun _ _ => none)).observe g s).1 = [] ∨ _
    rw [Block.observe]
    cases Block.decode p s with
    | none => exact Or.inl rfl
    | some x =>
      refine Or.inr ⟨x.owner,x.sector,x.step,
        (r.block True (fun _ _ => none)).live x.owner x.sector,r.readFill x.owner x.sector,rfl,?_⟩
      intro i hi
      exact r.readRank real.1 real.2.1 (r.realOperands real) _ _ i (Finset.mem_filter.mp hi).2
  rw [← eq]
  exact slotRanks (H := fun u => g (ringQuery u)) (fun _ => rfl) (fun _ => rfl) slots

#print axioms lookupAt
#print axioms atOffer
#print axioms extract
end Vectors

end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
