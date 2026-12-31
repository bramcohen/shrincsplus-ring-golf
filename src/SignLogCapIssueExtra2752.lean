import SignLogCapIssueInstall2752
import SignLogRingPaidSearch2752

/-! The extra frame words (16, 24 and the 27 log words at 0x58200 + 8e) through the
physical ring run to the first seek: metadata (`Ordinary.outside`), rows (`Safe`),
copy (`Row2.Output.other`, `Written.bounds`), menu clear (`OutsideMenu`) and dispatch
(the tree frame away from 0x18f8 and 0x2008). Trace spec, "Failure frame and ring
installation", on bramcohen/w2-installed-grid. The wrappers `Twin.clear_extra`,
`after_clear_extra`, `compared_search_extra` and `paid_search_extra` repeat the
originals and keep the same endpoint states. -/
set_option autoImplicit false

namespace Alias29.U2752.LogCap
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64

theorem ExtraWord.bounds {q : Word} (hq : ExtraWord q) :
    q.toNat = 16 ∨ q.toNat = 24 ∨ (0x58200 ≤ q.toNat ∧ q.toNat ≤ 0x58200 + 8*26) := by
  rcases hq with rfl|rfl|⟨e,he,rfl⟩
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · refine .inr (.inr ?_)
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    omega

/-- The extra words are kept from s to t. -/
def ExtraKeep (s t : MachineState) : Prop := ∀ q, ExtraWord q → t.getMem q = s.getMem q

theorem ExtraKeep.trans {s t u : MachineState} (a : ExtraKeep s t) (b : ExtraKeep t u) :
    ExtraKeep s u := fun q hq => (b q hq).trans (a q hq)

end Alias29.U2752.LogCap

namespace Alias29.U2752.Signer.Scan.RingRows.Twin
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.SignerLog.Scan.TargetStages.RowWindow (Charge)
open Alias29.U2752.SignerLog.Scan.TargetStages (metadata_run Metadata)
open Alias29.U2752.SignerLog.Scan (Seeded)
open Stores.RingMeta (SameInputs)
open LogCharge (AtClear after_rows blocks_price)
open Alias29.U2752.LogCap (ExtraWord ExtraKeep)
set_option maxRecDepth 20000
set_option maxHeartbeats 2100000
attribute [local irreducible] price

variable {s t u v w : MachineState} {d k : ℕ}

/-- Metadata, rows and copy keep the extra words. -/
theorem rows_extra {h : Hash} (pre : Metadata h s v k) (frame : Frame v u)
    (out : Row2.Output u w d) (hi : d ≤ 6) : ExtraKeep s w := by
  intro q hq
  have b := hq.bounds
  have cap : 8*2^d ≤ 512 := by
    have := Nat.pow_le_pow_right (n := 2) (by decide) hi
    omega
  have n1 : q ≠ 4096 := fun e => by subst e; revert b; decide
  have n2 : q ≠ 4112 := fun e => by subst e; revert b; decide
  refine (out.other q ?_).trans ((frame q ?_).trans (pre.data.outside q n1 n2 ?_))
  · intro wr
    have := wr.bounds cap
    omega
  · rcases b with b|b|b
    · exact .inl (by omega)
    · exact .inl (by omega)
    · exact .inr (.inr (.inr (.inr (.inl ⟨by omega,by omega⟩))))
  · omega

/-- `clear`, also keeping the extra words on the left. -/
theorem clear_extra (h : Hash) {entry : MachineState} (l : Entry d s) (r : Entry d t)
    (lo : 4 ≤ d) (hi : d ≤ 6) (eq : SameInputs s t) (guard : t.getByte 5166 = s.getByte 5166)
    (seed : Seeded entry s) (other : Seeded entry t) (legal : Legal d s) :
    ∃ u v, Cleared h d s t u v ∧ ExtraKeep s u := by
  obtain ⟨a,i,first⟩ := metadata_run l.pc h
  obtain ⟨b,j,second⟩ := metadata_run r.pc h
  have start := LogCharge.initial first.data l.state l.height lo hi
  have next := LogCharge.initial second.data r.state r.height lo hi
  have common := Common.start eq guard seed other first.data second.data
  obtain ⟨x,y,rows⟩ := descend h 44 (by decide) start next first.data.entry second.data.entry
    common (fun ne => (ne rfl).elim)
  have left := rows.left
  have right := rows.right
  rw [blocks_price first.data l.caps 44 le_rfl] at left right
  obtain ⟨u,lu,cu,ou⟩ := after_rows h lo hi first left rows.pc rows.l rows.frame
  obtain ⟨v,rv,cv,ov⟩ := after_rows h lo hi second right rows.other rows.r rows.frame'
  have ok := coverage legal hi l.caps first.data
  exact ⟨u,v,⟨lu,rv,cu,cv,x,y,rows.copied ok ou ov⟩,rows_extra first rows.frame ou hi⟩

#print axioms rows_extra
#print axioms clear_extra
end Alias29.U2752.Signer.Scan.RingRows.Twin

namespace Alias29.U2752.SignerLog.Scan.TargetStages
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Alias29.Contest.SaltWire (Salt)
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.Digest (Place Mark)
open Stores.Owner (Height OutsideMenu OutsideTree)
open Stores.Owner.LogRows (Dispatched Beyond dispatch)
open Stores.Menu (AtSeek Parameters)
open Stores.RingMeta (SameInputs SameRows)
open Attached.Route (Ring height FixedHead OwnerInputs)
open RingRows.Twin (Legal Agree)
open RingRows.LogCharge (AtClear)
open RowWindow (Charge)
open Issue (Prefix ownerStop)
open Alias29.U2752.LogCap (ExtraWord ExtraKeep)
set_option maxRecDepth 20000
set_option maxHeartbeats 2100000
attribute [local irreducible] RingRows.price

variable {entry tree old s t u v d' : MachineState} {d : Height}

/-- The menu clear and the tree installer keep the extra words (`installed`). -/
theorem installed_extra (first : AtSelect d s u) (second : Dispatched d u t) :
    ExtraKeep s t := by
  obtain ⟨w,tree,_,_,_,_,mem⟩ := second.tree
  intro q hq
  have b := hq.bounds
  have ne : q ≠ 0x18f8 := fun e => by subst e; revert b; decide
  have packet : q ≠ 0x2008 := fun e => by subst e; revert b; decide
  exact (tree.frame q ⟨packet,by omega,by omega⟩ (by unfold Beyond; omega)).trans
    ((mem q ne).trans (first.frame _ (by unfold OutsideMenu; omega)))

/-- `after_clear`, also keeping the extra words. -/
theorem after_clear_extra (h : Hash) (a : Parameters s) (r : AtClear d.value.toNat s u) :
    ∃ t, Charge h u t 0 28099 ∧ SearchStart d s t ∧ KeptCopy u t ∧ ExtraKeep u t := by
  obtain ⟨v,prep,start⟩ := select_start (d := d) h r
  obtain ⟨t,run,out⟩ := dispatch start.pc start.stack start.depth
  have endpc : t.pc = d.seek := by
    obtain ⟨_,tree,_⟩ := out.tree
    exact tree.seek.pc
  have pre := Issue.OwnerExit.stopped h run (by rw [endpc]; cases d <;> decide)
  have cost : Charge h v t 0 (d.total+390) :=
    ⟨fun post ok => .steps (o := 0) run (.next ok),_,pre,by omega⟩
  exact ⟨t,(prep.trans cost).weaken (by cases d <;> decide),
    search_start a ⟨u,r,start⟩ out,installed start out,installed_extra start out⟩

variable {n k : ℕ} {sa : Salt} {p : Place} {a : BitVec 256}

/-- `compared_search`, also keeping the extra words on the physical side. -/
theorem compared_search_extra (ring : Ring retryExtra old d' p n k s) (primed : Primed p a sa t)
    (eq : SameInputs s t) (base : OfferBase s t) (guard : t.getByte 5166 = s.getByte 5166)
    (legal : Legal (height p).value.toNat s) (salt : SaltWords sa s)
    (seed : Seeded entry old) (other : Seeded entry t) (h : Hash) :
    ∃ u v, ComparedSearch h p a sa s t u v ∧ ExtraKeep s u := by
  have lo : 4 ≤ (height p).value.toNat := by cases height p <;> decide
  have hi : (height p).value.toNat ≤ 6 := by cases height p <;> decide
  have low : Seeded entry s :=
    fun x hx => (ring.extra x (.inl (.inr (.inl hx)))).trans (seed x hx)
  obtain ⟨x,y,run,keepX⟩ := RingRows.Twin.clear_extra (d := (height p).value.toNat) (s := s)
    (t := t) h
    ⟨ring.pc,ring.base,congrArg BitVec.toNat ring.height,ring.parameters.caps⟩
    ⟨primed.pc,primed.stack,congrArg BitVec.toNat primed.height,primed.parameters.caps⟩
    lo hi eq guard low other legal
  obtain ⟨u,lu,fu,ku,eu⟩ := after_clear_extra (d := height p) h ring.parameters run.l
  obtain ⟨v,rv,fv,kv⟩ := after_clear (d := height p) h primed.parameters run.r
  obtain ⟨_,_,data⟩ := run.copied
  have fix := data.left.fixed data.right ((salt.seek run.l.storage).eq (primed.salt.seek run.r.storage))
    data.guard data.sibling
  have labels : SameLabels (height p).value.toNat x y := data.label
  refine ⟨u,v,⟨run.left.trans lu,run.right.trans rv,fu,fv,?_,base.seek fu.ready fv.ready,
    primed.seek fv.ready fv.storage,fix.move ku.inputs kv.inputs,labels.move hi ku kv⟩,
    keepX.trans eu⟩
  intro i hi j hj
  rw [fv.ready.records i hi,fu.ready.records i hi,eq.byte_eq i hi j hj]

variable {i j : ℕ} {mark : Mark} {fs : Uniform2752.Loop.History Place} {h : Hash}

/-- `paid_search`, also keeping the extra words from the ring to the physical first seek. -/
theorem paid_search_extra {sk : SecretKey} {m : Message}
    (top : OwnerStartup sk m h)
    (live : LogCap.ScanAt (LogCap.tailEntry sk m) tree h mark fs i j old)
    (paid : Paying old t i a p) (run : Steps image t 310 424 d')
    (ring : Ring retryExtra old d' p n k s)
    (pick : Uniform2752.Digest.pick mark a = some p)
    (sa : Salt) (salt : SaltWords sa s) :
    let z := ownerStart (evalWithAnswerFn h (startup sk m)) sa a p (readTarget s)
    Prefix image h ownerStop z (z.setPC 0x69cc) 1 ∧
      ∃ u v, ComparedSearch h p a sa s (z.setPC 0x69cc) u v ∧ ExtraKeep s u := by
  intro z
  have high : Stores.Menu.High (LogCap.tailEntry sk m) (evalWithAnswerFn h (startup sk m)) := top.high
  have init : LogCap.tailEntry sk m = initialState legacy2752 .sign (sk,m) := legacy_initial _
  rw [init] at high
  obtain ⟨jump,primed⟩ := top.primed sa (readTarget s) pick
  obtain ⟨eq,guard⟩ := paid_inputs_guard (sk,m) live init paid run ring high pick sa (readTarget s)
  have legal := legal_left eq guard (legal_owner (sk,m) high pick sa (readTarget s))
  have other : Seeded (LogCap.tailEntry sk m) z :=
    owner_seed top.seed sa a p (readTarget s)
  have same : SameInputs s (z.setPC 0x69cc) :=
    ⟨eq.packedPos,eq.bitsWord,eq.row,eq.height,eq.caps,eq.digits⟩
  exact ⟨jump,compared_search_extra ring primed same (base_of_ring ring eq pick rfl) guard
    legal salt live.carry.seed (fun q hq => other q hq) h⟩

#print axioms installed_extra
#print axioms after_clear_extra
#print axioms compared_search_extra
#print axioms paid_search_extra
end Alias29.U2752.SignerLog.Scan.TargetStages
