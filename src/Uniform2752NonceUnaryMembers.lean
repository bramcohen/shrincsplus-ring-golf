import Uniform2752NonceVisitMembers

/-! Match all unary sources at the next degree using projected live labels. See NonceCount2752.md. -/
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


open Physical (Slot nextSlot child)
open Installed (MiddleVisit Menu)
open Installed.Supplier (Var)
variable {p : P} {L : Vectors} {m : Menu Var} {g : Hash} {o : Owner p} {t : Fin 6}

theorem unaryMember (vis : m.visits = L.reads.requests.cache.examined)
    {r : Ring} (tag : Physical.kind m.active r = .unary)
    (pos : 0 < (nextSlot r).degree) (mem : r.x ∈ L.lookup (nextSlot r)) :
    MiddleVisit m g r :=
  Installed.unaryVisit g vis tag ⟨r.x,mem⟩ (L.unary_mem _ pos ⟨r.x,mem⟩) rfl

theorem trailMembers (vis : m.visits = L.reads.requests.cache.examined)
    (yes : L.success p) (active : m.active p) (i : Rank p t)
    (mem : yes.choose.2.2.present o t i) (H : Ring → Word) (r : Fin 2) (s : Fin 256)
    (fit : s.val < (if r.val = 0 then 2 else 4) * owners p) (x : Alphabet)
    (dec : ∀ d : Fin 8, d.val < 7 →
      Block.decode p ⟨widen (packed p),r.val,s.val,7-d.val⟩ = some ⟨o,t,d⟩)
    (valAt : ∀ d : Fin 8, L p o t d i = eval H (trail p r s d.val) x) :
    TrailVisits p H (MiddleVisit m g) r s x := by
  intro k hk
  let d : Fin 8 := ⟨k,by omega⟩
  let a := stepPort p r s k (eval H (trail p r s k) x)
  have hit : Physical.kind m.active a = .unary :=
    (Physical.unary_iff _ _).mpr ⟨⟨p,⟨rfl,fit⟩,active⟩,by change 6-k < 7; omega,rfl,rfl⟩
  apply unaryMember vis hit (Nat.zero_lt_succ _)
  have slot : nextSlot a = ⟨widen (packed p),r.val,s.val,7-d.val⟩ := by
    change (⟨widen (packed p),r.val,s.val,6-k+1⟩ : Slot) =
      ⟨widen (packed p),r.val,s.val,7-k⟩
    rw [show 6-k+1 = 7-k by omega]
  have decoded : Block.decode p (nextSlot a) = some ⟨o,t,d⟩ := slot.symm ▸ dec d hk
  have src := Vectors.projectedMem yes (s := nextSlot a) rfl decoded i mem
  rw [valAt d] at src
  exact src

#print axioms unaryMember
#print axioms trailMembers


end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
