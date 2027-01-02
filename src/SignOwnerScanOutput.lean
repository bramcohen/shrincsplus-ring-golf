import SignOwnerScanFields

/-! Continue the selected branch of the last child and owner scan
through the path writer, openings, packer and HALT. -/
namespace Alias29.U2752.Signer.Scan.Stores.OwnerOffer.Batch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Uniform2752.Digest (Place)
open RingRows (Run)
open PathWire (ownerRow observed Linked Header MenuLinks ZeroPads)
open OwnerCodec (tip)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

variable {start s t u old d : MachineState} {h : Tree} {q : Hash}
  {p : Place} {a : BitVec 256} {k inserts : Nat}
  {g : HT3.Loop.Layout} {parent m r : Nat}

local notation "picked" => ownerRow a (PathWire.profile p)
local notation "pairs" => observed (PathWire.profile p) picked u

/-- Remaining path and input bounds refer to the winning offer.
The decoded output, its source fields, and the run from the start
of the prefix refer to a single final state. -/
def Outputs (f : Attached.Route.Records p a old d u) (q : Hash)
    (start t : MachineState) (blocks : Nat) :=
  Linked (PathWire.profile p) picked u →
  MenuLinks (tip picked pairs u) →
  ∀ small : f.Bounded, ZeroPads old →
  ∀ ok : OwnerFinish.Ranges (OwnerFinish.input picked pairs u (q (query u))),
  let sig := ok.head.attach (f.pathFields small)
  ∃ v cost, f.Tail q t sig v cost ∧
    ∃ n c, ∀ fuel, evalWithAnswerFn q (Riscv.execute image
      (fuel+Attached.Route.Records.tailAllowance p+n) start) =
        ⟨.success,v,c+cost,blocks⟩

private theorem ranges {x y : Nat → Nat} (same : ∀ i, i < 144 → y i = x i)
    (ok : OwnerFinish.Ranges x) : OwnerFinish.Ranges y := by
  refine ⟨?_,?_,fun i => ?_,?_,fun i => ?_,?_,?_,fun i => ?_⟩
  · rw [same _ (by decide)]; exact ok.salt
  · rw [same _ (by decide)]; exact ok.guard
  · rw [same _ (by omega)]; exact ok.marks i
  · rw [same _ (by decide)]; exact ok.lastTip
  · rw [same _ (by omega)]; exact ok.leafNonce i
  · rw [same _ (by decide)]; exact ok.ringNonce
  · rw [same _ (by decide)]; exact ok.top
  · rw [same _ (by omega)]; exact ok.leaf i

private theorem fields_unique {k : Fin 4} {x y : Wire.Sig2752 k}
    (same : Wire.fields x = Wire.fields y) : x = y := by
  apply Wire.pack_injective k
  apply BitVec.eq_of_toNat_eq
  rw [(Wire.pack_toNat x).1,(Wire.pack_toNat y).1,same]

/-- Move all field and pointer conditions back to scan-entry memory,
with just the winning pair supplied by the later scans. -/
theorem Reads.outputs {b : Nat} (h : Reads s u) (f : Attached.Route.Records p a old d s)
    (out : Outputs (h.kept.retains.records f) q start t b) :
    Outputs f q start t b := by
  intro links menu small z ok
  obtain ⟨menu',head⟩ := h.head links menu q
  have small' : (h.kept.retains.records f).Bounded := by
    intro i
    rw [h.sibling_eq f links]
    exact small i
  obtain ⟨v,cost,tail,run⟩ := out (h.linked links) menu' small' z (ranges head ok)
  have fields : Wire.fields (ok.head.attach (f.pathFields small)) = f.emittedFields q := by
    rw [ok.fields]
    rfl
  have eq := fields_unique ((tail.fields.trans (h.fields f links menu q)).trans fields.symm)
  rw [eq] at tail
  refine ⟨v,cost,⟨fields,?_,tail.cycles,tail.data,tail.decoded,tail.run⟩,run⟩
  intro i
  exact ⟨_,f.prior.earlier.source_at _ _ i,small i,rfl⟩

/-- The scans supply the pair and the positive callback supplies
the screen and veto decisions. The prefix supplies the selectors
and cursor even if it has passed over multiple failed offers. -/
theorem Winner.outputs (w : Winner h q s u t k)
    (caller : h.link = (Attached.Route.height p).link)
    (pre : Run q start s inserts) (hold : Retains start s)
    (f : Attached.Route.Records p a old d start) (header : Header start) :
    Outputs ((hold.trans w.kept.retains).records f) q start t (inserts+(k+1)) := by
  intro links menu small z ok
  have all := hold.trans w.kept.retains
  obtain ⟨v,cost,out⟩ := (all.records f).from_return caller w.done w.back.2
    w.site.pair (all.header header) links menu small z ok
  obtain ⟨n,c,run⟩ := (pre.trans (w.pre.trans w.offer)).execute
  refine ⟨v,cost,out,n,c,?_⟩
  intro fuel
  rw [run,out.run _ _ (Nat.le_add_left _ _)]
  rfl

/-- Begin before the final left child. Count its insertions and
the offers in the second pass separately. On selection the same
execution packs the winning fields and returns success. -/
theorem Last.to_output (last : Last h g parent m r start) (ctrl : Control h start)
    (caller : h.link = (Attached.Route.height p).link)
    (f : Attached.Route.Records p a old d start) (header : Header start) (hash : Hash) :
    ∃ s t ins offers, Run hash start s ins ∧ Pass h hash s t offers ∧
      Run hash start t (ins+offers) ∧ ins ≤ g.cap ∧
      (count t).toNat + offers = (count start).toNat ∧ Retains start t ∧
      (Callback.Back h t 0 ∨ Callback.Back h t 4 ∨
        ∃ u k, offers = k+1 ∧ ∃ win : Winner h hash s u t k,
          ∃ keep : Retains start s,
            Outputs ((keep.trans win.kept.retains).records f) hash start t (ins+offers) ∧
            Outputs ((keep.trans (Retains.withPair s u)).records f) hash start t (ins+offers)) := by
  obtain ⟨s,_,ins,_,pre,out,_,w⟩ := ready last hash
  obtain ⟨control,budget⟩ := last.control out ctrl
  obtain ⟨t,offers,pass⟩ := finish_with_winner w control hash
  have hold := last.retains out
  refine ⟨s,t,ins,offers,pre,pass,pre.trans pass.run,out.count,
    pass.debit.trans (congrArg BitVec.toNat budget),hold.trans pass.kept.retains,?_⟩
  rcases pass.outcome with miss|stop|⟨u,k,eq,win⟩
  · exact .inl miss
  · exact .inr (.inl stop)
  refine .inr (.inr ⟨u,k,eq,win,hold,?_⟩)
  rw [eq]
  have actual := win.outputs caller pre hold f header
  exact ⟨actual,win.reads.outputs _ actual⟩

end Alias29.U2752.Signer.Scan.Stores.OwnerOffer.Batch
