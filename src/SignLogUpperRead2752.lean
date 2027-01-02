import SignLogUpperRootStep2752
import SignLogCapPacket2752
import SignLogInstalledUpper2752
namespace Alias29.U2752.LogHeap.Logical.Upper
section
open Uniform2752.GiveUp.LogRows.Orders
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1400000
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (w count cut choose)
open Traverse
open Alias29.Shortage (Ans)
open scoped Classical
variable {l : Layer} {M : ℕ → List Label} {H G : Heap} {a j n u : ℕ}
  {t : ℕ} {cu : BitVec 32} {xs : List Index} {I : Inputs} {h : Hash} {s : MachineState}

variable {x : Index} {L : Ledger} {k : ℕ}

theorem internal_case (hc : seekCase l H = .descend ∨ seekCase l H = .row) :
    H.active < count l / 2 := by
  have four := count_four l
  by_cases root : H.active = 1
  · omega
  by_contra bad
  have tip : count l / 2 ≤ H.active := by omega
  unfold seekCase at hc
  rw [if_neg root,if_pos tip] at hc
  split at hc <;> rcases hc with e|e <;> cases e

theorem Walk.seek (size : Sizes l M) (live : Live l I ⟨H,.seek,L⟩ s)
    (w : Walk l M ⟨H,.seek,L⟩ (x::xs)) :
    Walk l M (seekNext l H L) (x::xs) := by
  have seek : AtSeek l I H s := live.1.1
  have ⟨lo,hi⟩ := seek.active
  have sh : Shape l H none := live.1.2.2
  obtain ⟨n,b,need,d⟩ := w
  unfold seekNext
  cases e : seekCase l H with
  | full =>
    have ne := full_ne e
    have two : 2 ≤ H.active := by omega
    have room : H.top.recs.length < capacity l H.active :=
      Nat.lt_of_lt_of_le (need _ (UpPath.self _) two) (size.cap _ two hi)
    unfold seekCase at e
    rw [if_neg ne,if_neg (Nat.not_le_of_lt room)] at e
    split_ifs at e <;> cases e
  | tip => exact ⟨n,b,need,d⟩
  | row => exact ⟨n,b,need,d⟩
  | descend =>
    have join := internal_case (.inl e)
    have more := size.demand d need lo join
    exact ⟨n,b.shift H.supplier,b.descend sh need lo join (descend_facts e).1 more,d⟩

theorem Walk.row (size : Sizes l M) (live : Live l I ⟨H,.row,L⟩ s)
    (w : Walk l M ⟨H,.row,L⟩ (x::xs)) (h : Hash) :
    Walk l M (succ l I h ⟨H,.row,L⟩) (x::xs) := by
  obtain ⟨here,_,hc,_⟩ := live.1.1
  have sh : Shape l H none := live.1.2.2
  have lo := here.active.1
  have hi := internal_case (.inr hc)
  obtain ⟨n,b,need,d⟩ := w
  rw [succ_row]
  split
  next two =>
    exact b.row size need d two hi (sh.partner _ lo hi) (b.row_front two hi (row_cur hc)) L
  next small =>
    have one : H.active = 1 := by omega
    have top : H.top = H.frame 1 := by rw [Heap.top,one]
    have nz : (H.frame 1).cur ≠ 0 := top ▸ row_cur hc
    exact b.root_step size need d one (b.root_front size nz) L

theorem Walk.resume (size : Sizes l M) (live : Live l I ⟨H,.resume k,L⟩ s)
    (w : Walk l M ⟨H,.resume k,L⟩ (x::xs)) (h : Hash) :
    Walk l M (succ l I h ⟨H,.resume k,L⟩) (x::xs) := by
  have ret : AtResume l I H s k := live.1.1
  have ⟨two,lt⟩ := ret.active
  have sh : Shape l H (some k) := live.1.2.2
  have lo : 1 ≤ H.active/2 := by omega
  have even : count l % 2 = 0 := by cases l <;> decide
  have hi : H.active/2 < count l / 2 := by omega
  have z := sh.resume_facts.2.2.1
  have made : H.made (some k) (H.active/2) := .inr ⟨rfl,rfl⟩
  obtain ⟨n,b,need,d⟩ := w
  have front := b.charge sh lo hi z made (size.demand d need lo hi)
  have pop : Board l M H.popped n 0 := b.shift _
  have up : Need M H.popped H.popped.active := need.shift _
  rw [succ_resume]
  split
  next deep =>
    have ge : 2 ≤ H.active/2 := by omega
    have cnt : counter H n 0 (H.active/2) = (H.frame (H.active/2)).recs.length := by
      unfold counter
      rw [if_neg (show H.active/2 ≠ 1 by omega),if_neg (show H.active/2 ≠ 0 by omega)]
    rw [cnt] at front
    exact pop.row size up d ge hi (sh.partner _ lo hi) front L
  next shallow =>
    have one : H.active/2 = 1 := by omega
    rw [one] at z front
    exact pop.root_step size up d one (root_start (H := H) z front) L
end
section
open Uniform2752.GiveUp.LogRows.Orders
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1400000
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (w count cut choose)
open Traverse
open Alias29.Shortage (Ans)
open scoped Classical
variable {l : Layer} {M : ℕ → List Label} {H G : Heap} {a j n u : ℕ}
  {t : ℕ} {cu : BitVec 32} {xs : List Index} {I : Inputs} {h : Hash} {s : MachineState}

structure Catalog (l : Layer) (I : Inputs) (h : Hash) (M : ℕ → List Label)
    : Prop extends Sizes l M where
  distinct : ∀ j, 2 ≤ j → j < count l → (M j).Nodup
  buckets : ∀ j, j = 2 ∨ j = 3 → ∀ k,
    Bounded (LogHeap.modulus l (j/2)) ((M j).take k)
  tip : ∀ H s, TipAt l I H s →
    (M H.active)[H.top.recs.length]? = some (tipDec l (tipAnswerH l I h H))
  join : ∀ H s i j, MatchAt l I H s i j →
    (line l M H.active).allPairs[H.top.recs.length]? = some (operands H i j) →
    (M H.active)[H.top.recs.length]? = some (OwnerModel.labelDec (h (pairQuery l I H i j)))

variable {y : Label} {L : Ledger}

theorem Catalog.next (cat : Catalog l I h M) (two : 2 ≤ H.active) (lt : H.active < count l)
    (read : (M H.active)[H.top.recs.length]? = some y) :
    y ∉ (M H.active).take H.top.recs.length ∧
    (M H.active).take (H.top.recs.length+1) = (M H.active).take H.top.recs.length ++ [y] ∧
    H.top.recs.length + 1 ≤ (M H.active).length := by
  obtain ⟨bound,rfl⟩ := List.getElem?_eq_some_iff.mp read
  exact ⟨nodup_getElem_not_mem_take (cat.distinct _ two lt) bound,
    take_add_one_eq_snoc _ bound,bound⟩

theorem insert_grow (two : 2 ≤ H.active) (F : Frame)
    (st : F.step = H.top.step) (cur : F.cur = H.top.cur)
    (len : F.recs.length = H.top.recs.length + 1)
    (same : G.frame = Function.update H.frame H.active F)
    (act : G.active = H.active) (veto : G.veto = H.veto) :
    Grow H G ∧ (G.frame H.active).recs = F.recs := by
  have eq : G.frame H.active = F := by rw [same,Function.update_self]
  exact ⟨⟨two,act,veto,by rw [eq,st],by rw [eq,cur],by rw [eq,len],
    fun j ne => by rw [same,Function.update_of_ne ne]⟩,by rw [eq]⟩

theorem Board.insert (b : Board l M H n u) (need : Need M H H.active)
    (d : Demand (line l M 1) pack n xs) (sh : Shape l H none)
    (pend : u = H.active ∨ (u = 0 ∧ count l / 2 ≤ H.active))
    {rs : List Rec} (grow : Grow H G ∧ (G.frame H.active).recs = rs)
    (eq : (M H.active).take (H.top.recs.length+1) = (M H.active).take H.top.recs.length ++ [y])
    (lt : H.top.recs.length + 1 ≤ (M H.active).length)
    (shown : Shows (LogHeap.modulus l (H.active/2)) rs
      ((M H.active).take H.top.recs.length ++ [y])) :
    Running l M G (G.active/2) xs := by
  obtain ⟨g,same⟩ := grow
  have zero := (sh.path _ (UpPath.self H.active) g.two).2.1
  refine ⟨n,b.grow g pend zero ?_,g.need need,d⟩
  unfold DataAt
  rw [g.len,eq,same]
  exact ⟨lt,shown⟩

theorem Walk.tip (cat : Catalog l I h M) (live : Live l I ⟨H,.tip,L⟩ s)
    (w : Walk l M ⟨H,.tip,L⟩ xs) : Walk l M (succ l I h ⟨H,.tip,L⟩) xs := by
  obtain ⟨here,pc,hc⟩ := live.1.1
  have a := TipAt.of_case here pc hc
  have lo := a.tip
  have hi := here.active.2
  have two : 2 ≤ H.active := by have := count_four l; omega
  obtain ⟨n,b,need,d⟩ := w
  obtain ⟨fresh,eq,lt⟩ := cat.next two hi (cat.tip H s a)
  let v := tipAnswerH l I h H
  have old : Shows (LogHeap.modulus l (H.active/2)) H.top.recs
      ((M H.active).take H.top.recs.length) := (b.data _ two hi).2
  obtain ⟨clear,shown⟩ := old.tip lo hi fresh
  have grow := insert_grow (G := H.tipped l v none) two (tipFrame l H v none)
    rfl rfl (by simp [tipFrame]) rfl rfl (by simp [Heap.tipped])
  rw [succ,clear]
  exact b.insert need d live.1.2.2 (.inr ⟨rfl,lo⟩) grow eq lt shown
end
section
open Uniform2752.GiveUp.LogRows.Orders
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1400000
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (w count cut choose)
open Traverse
open Alias29.Shortage (Ans)
open scoped Classical
variable {l : Layer} {M : ℕ → List Label} {H G : Heap} {a j n u : ℕ}
  {t : ℕ} {cu : BitVec 32} {xs : List Index} {I : Inputs} {h : Hash} {s : MachineState}

open Signer.Scan.Attached.Route.LowerCall (parent Preserved)
open Signer.Scan.Stores.UpperOffer (query)

variable {i : ℕ} {L : Ledger} {o : MachineState} {f : Index → Ans}

theorem Walk.matched (cat : Catalog l I h M) (live : Live l I ⟨H,.matched i j,L⟩ s)
    (w : Walk l M ⟨H,.matched i j,L⟩ xs) : Walk l M (matchedNext l I h H i j L) xs := by
  have a : MatchAt l I H s i j := live.1.1
  have hi := a.here.active.2
  have two := a.deep
  obtain ⟨n,b,need,d,read⟩ := w
  obtain ⟨fresh,eq,lt⟩ := cat.next two hi (cat.join H s i j a read)
  let v := h (pairQuery l I H i j)
  have old : Shows (LogHeap.modulus l (H.active/2)) H.top.recs
      ((M H.active).take H.top.recs.length) := (b.data _ two hi).2
  unfold matchedNext
  split
  next deep =>
    obtain ⟨clear,shown⟩ := old.merge i j fresh
    have grow := insert_grow (G := H.matched l i j v none) two (matchedFrame l H i j v none)
      rfl rfl (matchedFrame_length l H i j v none) rfl rfl (by simp [Heap.matched])
    rw [clear]
    exact b.insert need d live.1.2.2 (.inl rfl) grow eq lt shown
  next child =>
    have bound := cat.buckets H.active (by omega) (H.top.recs.length+1)
    rw [eq] at bound
    obtain ⟨ok,shown⟩ := old.child i j (by omega) fresh bound
    have grow := insert_grow (G := H.appended l i j v) two (appendedFrame l H i j v)
      rfl rfl (appended_len l H i j v) rfl rfl rfl
    rw [if_pos ok]
    exact b.insert need d live.1.2.2 (.inl rfl) grow eq lt shown

theorem Catalog.step (cat : Catalog l I h M) (c : Config) (s : MachineState)
    (x : Index) (xs : List Index) (live : Live l I c s) (go : c.phase ≠ .stopped)
    (w : Walk l M c (x::xs)) : Walk l M (succ l I h c) (x::xs) := by
  obtain ⟨H,ph,L⟩ := c
  cases ph with
  | seek => exact Walk.seek cat.toSizes live w
  | tip => exact Walk.tip cat live w
  | row => exact Walk.row cat.toSizes live w h
  | matched i j => exact Walk.matched cat live w
  | resume k => exact Walk.resume cat.toSizes live w h
  | stopped => exact absurd rfl go

def ReadsRoot (l : Layer) (I : Inputs) (h : Hash) (o : MachineState) (f : Index → Ans) : Prop :=
  ∀ H t i, RootHit l I H t → Preserved o t →
    i < (H.frame (H.pa 1)).recs.length →
    (H.frame 1).cur = (recAddr l (H.pa 1) i + 28).truncate 32 →
    h (query (parent l) t) = f (pack (rootPair H i))

theorem Catalog.predicts (cat : Catalog l I h M) (read : ReadsRoot l I h o f) :
    Predicts l I h o f (Walk l M) := by
  refine ⟨cat.step,fun _ _ _ w stop => w.at_root stop,?_⟩
  intro c x xs t w stop hit kept
  obtain ⟨clear,tail,i,lt,link,head⟩ := w.emit stop
  exact ⟨clear,by rw [head]; exact read _ _ i hit kept lt link,tail⟩

theorem Catalog.start (cat : Catalog l I h M) (read : ReadsRoot l I h o f)
    (order : xs <+: (line l M 1).allPairs.map pack) :
    ∃ A, Predicts l I h o f A ∧ A (initial l) xs :=
  ⟨Walk l M,cat.predicts read,Walk.initial cat.toSizes order⟩
end
section
open Uniform2752.GiveUp.LogRows.Orders
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1400000
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (w count cut choose)
open Traverse
open Alias29.Shortage (Ans)
open scoped Classical
variable {l : Layer} {M : ℕ → List Label} {H G : Heap} {a j n u : ℕ}
  {t : ℕ} {cu : BitVec 32} {xs : List Index} {I : Inputs} {h : Hash} {s : MachineState}

open Signer.Scan.Attached (resultPC)
open Signer.Scan.Attached.Route (Request Fields)
open Signer.Scan.Attached.Route.LowerCall (parent Preserved Safe)
open Signer.Scan.Stores.UpperOffer (query)
open SignerLog.Scan
open SignerLog.Scan.TargetStages (basePlace rowIndex)
open Uniform2752.Digest (Place)
open Uniform2752.CountScreen (newCT)
variable {i : ℕ} {p : Place} {o : MachineState}

theorem limb_low (r : Rec) : r.lo = BitVec.ofNat 64 (valOf r).val := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat]
  change r.lo.toNat = (r.lo.toNat + 2^64 * r.hi.toNat) % 2^64
  omega

theorem limb_high (r : Rec) : r.hi = BitVec.ofNat 64 ((valOf r).val / 2^64) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat]
  change r.hi.toNat = ((r.lo.toNat + 2^64 * r.hi.toNat) / 2^64) % 2^64
  omega

theorem limbs_of_records {a b : Rec}
    (left : RecAt s (s.getReg .x17) a) (right : RecAt s (s.getReg .x18) b) :
    OfferWire.Limbs s (valOf a,valOf b) :=
  ⟨left.lo.trans (limb_low a),left.hi.trans (limb_high a),
    right.lo.trans (limb_low b),right.hi.trans (limb_high b)⟩

theorem physical_slot (r : Realizes l I H s) (lo : 2 ≤ j) (hi : j < count l)
    (lt : i < (H.frame j).recs.length) :
    RecAt s (recAddr l j i) (slot (H.frame j).recs i) := by
  rw [slot_eq lt]
  exact r.recs j lo hi i lt

theorem recover_link (hi : j < count l) (lt : i < capacity l j) :
    ((recAddr l j i + 28).truncate 32).zeroExtend 64 = recAddr l j i + 28 := by
  have fit := lists_fit hi
  have off := rec_off (l := l) (off := 28) hi lt (by decide)
  rw [show (28 : Word).toNat = 28 from rfl] at off
  exact ze_trunc _ (by omega)

theorem root_limbs (hit : RootHit l I H s) (lt : i < (H.frame (H.pa 1)).recs.length)
    (link : (H.frame 1).cur = (recAddr l (H.pa 1) i + 28).truncate 32) :
    OfferWire.Limbs s (rootPair H i) := by
  obtain ⟨y,mem,saved,left,right⟩ := hit.partner
  have hi := pa_bound l H
  have lo : 2 ≤ H.pa 1 := by unfold Heap.pa; omega
  have room := hit.real.room _ lo hi
  obtain ⟨ext,nz⟩ := tagged_link hi room mem
  have eq : y = recAddr l (H.pa 1) i := by
    have e : y + 28 = recAddr l (H.pa 1) i + 28 := by
      rw [← ext,← saved,link,recover_link hi (Nat.lt_of_lt_of_le lt room)]
    exact add_right_cancel e
  subst y
  have made : H.made none 1 := .inl (fun e => nz (saved.symm.trans e))
  have four := count_four l
  have drawn := hit.shape.drawn 1 le_rfl (by omega)
  rw [if_pos made] at drawn
  have sup := physical_slot hit.real (j := H.dr 1) (i := (H.frame 1).step/2)
    (by unfold Heap.dr; omega) (by unfold Heap.dr; omega) (by omega)
  have part := physical_slot hit.real lo hi lt
  unfold rootPair candidate orient
  split
  next odd =>
    rw [if_pos odd] at left right
    rw [← left] at part
    rw [← right] at sup
    exact limbs_of_records part sup
  next even =>
    rw [if_neg even] at left right
    rw [← left] at sup
    rw [← right] at part
    exact limbs_of_records sup part
end
section
open Uniform2752.GiveUp.LogRows.Orders
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1400000
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (w count cut choose)
open Traverse
open Alias29.Shortage (Ans)
open scoped Classical
variable {l : Layer} {M : ℕ → List Label} {H G : Heap} {a j n u : ℕ}
  {t : ℕ} {cu : BitVec 32} {xs : List Index} {I : Inputs} {h : Hash} {s : MachineState}

open Signer.Scan.Attached (resultPC)
open Signer.Scan.Attached.Route (Request Fields)
open Signer.Scan.Attached.Route.LowerCall (parent Preserved Safe)
open Signer.Scan.Stores.UpperOffer (query)
open SignerLog.Scan
open SignerLog.Scan.TargetStages (basePlace rowIndex)
open Uniform2752.Digest (Place)
open Uniform2752.CountScreen (newCT)
variable {i : ℕ} {p : Place} {o : MachineState}
variable {A : Word → Prop} {old decoded : MachineState} {b : ℕ}

theorem fields_safe {q : Word} (hq : Signer.Scan.Attached.Route.Fields q) : Safe q := by
  unfold Signer.Scan.Attached.Route.Fields at hq
  rcases hq with h|h|rfl
  · exact .inl ⟨by omega,by intro e; rw [e] at h; exact absurd h (by decide)⟩
  · exact .inl ⟨by omega,by intro e; rw [e] at h; exact absurd h (by decide)⟩
  · unfold Safe
    decide

theorem request_read (req : Request A old decoded (basePlace p l) n b l o)
    (I : Inputs) (h : Hash) :
    ReadsRoot l I h o (InstalledRows.replies (rowIndex l) p h) := by
  intro H t k hit keep lt link
  have fields : OfferWire.FieldsAt t (basePlace p l) :=
    OfferWire.fields req.coords (fun q hq => (keep q (fields_safe hq)).trans (req.fields q hq))
  exact congrArg h (OfferWire.lower fields (root_limbs hit lt link))

theorem request_order (req : Request A old decoded (basePlace p l) n b l o)
    {target : Fin (newCT (parent l).idx)}
    (carry : (o.getMem 0x18f0).toNat = target.val) (size : xs.length ≤ Offers.credit l)
    (build : ∀ u v, LowerFrames.Leaf l (resultPC l) o u → SignerLog.Leaf.Built l h u v →
      ∃ I M, Source l I v ∧ Catalog l I h M ∧ xs <+: (line l M 1).allPairs.map pack) :
    Offers.OrderedAfter h (basePlace p l) l target (InstalledRows.replies (rowIndex l) p h)
      xs o := by
  apply orderedAfter_of_predicts req.base carry size
  intro u v lead built
  obtain ⟨I,M,src,cat,order⟩ := build u v lead built
  obtain ⟨A,pred,start⟩ := cat.start (request_read req I h) order
  exact ⟨I,A,src,pred,start⟩
end
end Alias29.U2752.LogHeap.Logical.Upper
