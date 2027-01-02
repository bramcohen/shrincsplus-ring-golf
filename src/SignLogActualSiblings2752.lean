import SignLogSelectedWitness2752
import SignPathOwner
import SignOwnerPathInputs
import SignLogA5Slots2752
namespace Alias29.U2752.Signer.Scan.PathWire.Selected
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752.Digest (Place)
open HT3 (value)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

theorem tail_sources {p : Place} {s : MachineState} {ps : Lower.Pairs} {r : Nat}
    (entry : OwnerCodec.Returned (owner (profile p)) r (ownerStart (profile p)) ps s)
    (e : OwnerCodec.Earlier p s)
    (bound : ∀ i x, e.Source r ps i x → value x.1 x.2 < 131 * 2^120)
    (z : ZeroPads s) {path : OwnerCodec.Path (profile p)}
    (tail : Tail (profile p) r ps s path) :
    ∀ i, ∃ x, ∃ a : e.Source r ps i x,
      path i = Wire.pathField (profile p) i (value x.1 x.2) (bound i x a) := by
  obtain ⟨u,_,_,_,_,_,out⟩ := entry.opening
  obtain ⟨w,spec⟩ := (e.complete out).triples bound (OwnerCodec.pads out z)
  intro i
  have eq := tail i
  rw [← OwnerCodec.afterPath out (total _) (by omega)] at eq
  have same : path i = w i := Fin.ext (eq.symm.trans (spec i).1)
  obtain ⟨x,a,src⟩ := (spec i).2
  exact ⟨x,a,same.trans src⟩
end
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752.Digest (Place)
open HT3 (value)
open Alias29.Contest.SaltWire (Salt)
set_option maxRecDepth 22000
set_option maxHeartbeats 2200000

structure Opp where
  val : Fin 36 → Nat
  small : ∀ j, val j < 131 * 2^120

def Opp.fields (o : Opp) (k : Fin 4) : OwnerCodec.Path k :=
  fun j => Wire.pathField k j (o.val j) (o.small j)

variable {p : Place} {s y d : MachineState} {r : Nat} {h : Hash} {sa : Salt}

theorem Offer.actual (g : Offer s y (profile p) r h sa) (pr : Prior p d y)
    (top : TopSiblings p d)
    (lower : ∀ l, LowerSiblings p l (pr.pairs l) (pr.first l)) :
    ∃ o : Opp,
      (∀ j v, pr.earlier.Source r (observed (profile p) r s) j v →
        o.val j = value v.1 v.2) ∧
      ∀ path, Tail (profile p) r (observed (profile p) r s) y path →
        path = o.fields (profile p) := by
  obtain ⟨hit,good⟩ := g.done.selected_iff.mp g.hit
  have back := OwnerFinish.returned g.done hit good (g.saved.route g.header g.pair g.links)
  let ps := observed (profile p) r s
  have bound : ∀ j v, pr.earlier.Source r ps j v → value v.1 v.2 < 131 * 2^120 := by
    intro j v src
    rcases src with ⟨q,hq,_,rfl⟩|⟨l,q,hq,_,rfl⟩|⟨q,hq,_,rfl⟩
    · exact top q hq
    · exact lower l q hq
    · change value (ownerNode (profile p) r ps y q).1 (ownerNode (profile p) r ps y q).2 <
        131 * 2^120
      unfold ps
      rw [ownerNode_callback g.done back.trail (g.links.separated g.pair) q]
      exact g.small q hq
  let o : Opp := ⟨fun j =>
      value (pr.earlier.siblingAt r ps j).1 (pr.earlier.siblingAt r ps j).2,
    fun j => bound j _ (pr.earlier.source_at r ps j)⟩
  have same : ∀ j v, pr.earlier.Source r ps j v → o.val j = value v.1 v.2 := by
    intro j v src
    rw [← OwnerCodec.Earlier.source_eq src]
  refine ⟨o,same,?_⟩
  intro path tail
  funext j
  obtain ⟨v,src,eq⟩ := tail_sources back pr.earlier bound
    (g.done.path_span.pads.zero g.saved.pads) tail j
  apply Fin.ext
  rw [eq]
  change Verifier.pathQuotient _ (value v.1 v.2) =
    Verifier.pathQuotient _ (o.val j)
  rw [same j v src]
end
end Alias29.U2752.Signer.Scan.PathWire.Selected
