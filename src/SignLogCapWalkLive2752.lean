import SignLogCapWalkExit2752
import SignLogCapWalkAccount2752
import SignLogCapWalkEntry2752
import SignLogCapWalkSlots2752
import SignLogCapWalkBank2752
import SignLogCapWalkDescent2752
import SignLogCapFreshDraw2752
import SignLogCapLowerSuffix2752
import SignOwnerHitEntry
import SignLogCapChildAtRow2752

namespace Alias29.U2752.LogCap.OwnerWalk
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.Scan.Stores.OwnerOffer (Tree Pair count regs query Children)
open Signer.Scan.Stores.OwnerOffer.Callback (Resume Veto Back)
open Signer.Scan.Attached.Route (height)
open SignerLog.Scan.TargetStages.Issue.Opening (SelectedReturn)
open Uniform2752.Digest (Mark Place)
open Uniform2752.Loop (History)
open OwnerStart (Retry Returned)
variable {l : Tree} {z tree s t : MachineState} {h : Hash} {mark : Mark}
    {fs : History Place} {i j : Nat} {p : Place} {a : Budget} {live : Live}

def afterOffer (a : Budget) (s : MachineState) (v : BitVec 256) : Budget :=
  ⟨a.pairs,a.menus,a.offers-1,a.ordinary-offerCost s v⟩

theorem paid_edge (retry : Retry z tree h mark fs i j p s)
    (link : l.link = (height p).link) (stack : s.getReg .x2 = 0x18d0)
    (ctrl : s.getReg .x3 = 0x100000) (ra : s.getMem 0x100000 = l.link)
    (pc : s.pc = l.base) (pair : Pair (regs s)) (tab : Signer.OfferZero.Table s)
    (more : count s ≠ 0) (small : pad s < 14)
    (balance : a.offers = (count s).toNat) (room : credit s ≤ a.ordinary)
    (selected : ∀ t, Signer.Scan.Stores.OwnerOffer.Callback.Done l s t (h (query s)) → ¬ Veto s →
      Signer.Scan.Stores.OwnerOffer.Callback.Back l t 1 → Children s (regs s) t → SelectedReturn t)
    (resume : ∀ t, Signer.Scan.Stores.OwnerOffer.Callback.Done l s t (h (query s)) → Resume l s t →
      Retry z tree h mark fs i j p t → pad t < 14 →
      (count t).toNat + 1 = (count s).toNat →
      offerCost s (h (query s)) + 56 + credit t = credit s →
      live (afterOffer a s (h (query s))) t) :
    Edge h (Returned z tree h mark fs i j p) live a s := by
  obtain ⟨t,run,out⟩ := offer h pc ctrl stack ra more pair tab
  have left := debit_terminal (a := h (query s)) more small
  have pos := debit_positive more
  refine Edge.step .offer (offerCost s (h (query s))) (afterOffer a s (h (query s))) ?_ ?_ ?_
  · constructor <;> simp only [Ticket.fee,afterOffer] <;> omega
  · simp [Ticket.fee,Budget.fuel,Budget.blocks]
  · refine (run.bind (b' := 0) (o' := 0) ?_)
    rintro _ rfl
    apply FixedSegment.next
    rcases out with ⟨ok,notFour⟩|⟨_,back,flag,sp,keep⟩
    · have next := retry_callback retry ok.frame
      cases ok.exit with
      | stop four _ => exact (notFour four).elim
      | last _ _ back | veto _ _ back =>
        exact .inl (.inr ⟨next,back.1.trans link,ok.base,.inl back.2⟩)
      | select _ good back children => exact .inl (.inl (selected _ ok good back children))
      | resume no _ go =>
        have eq := debit_resume ok no more small
        exact .inr (resume _ ok go next (pad_resume ok no small).2 eq.1 eq.2)
    · exact .inl (.inr ⟨retry_callback retry keep,back.trans link,sp,.inl flag⟩)
end

section
open ShrincsGolf.Riscv RiscvZkvm.Rv64
open LogHeads.Bucket.Site.ChildInsert
open Signer.Scan.Stores.OwnerOffer (count)
inductive Phase where
  | rootFresh | rootPending | atOffer | rootBack | back | seek | tip | scan | down | pair
  deriving DecidableEq


def reserve (H m : Nat) : Phase → Nat
  | .rootFresh => 64*H
  | .rootPending => 64*H + 38
  | .atOffer => 64*H
  | .rootBack => 64*H + 34
  | .back => 64*(H-m) + 42
  | .seek => 64*(H-m) + 51
  | .tip => 64*(H-m) + 45
  | .scan => 64*(H-m) + 36
  | .down => 64*(H-m) + 18
  | .pair => 64*(H-m) + 18

structure Sums where
  int : Nat
  tip : Nat
  q : Nat
  tw : Nat
  idx : Nat
  cnt : Nat
  pad : Nat

def phi (H : Nat) (x : Sums) (r : Nat) : Nat :=
  4*(testsQ H - x.q) + 7*(probesT H - x.tw) + 2560*(24500 - x.idx) +
    700*(slotsF H - (x.int + x.tip)) + 2630*(tipsL H - x.tip) +
    206*x.cnt + 65536*(14 - x.pad) + r

def OK (H : Nat) (x : Sums) (r : Nat) (b : Budget) : Prop :=
  b.pairs = (slotsF H - tipsL H) - x.int ∧ b.menus = tipsL H - x.tip ∧
    b.offers = x.cnt ∧ phi H x r ≤ b.ordinary

def least (H : Nat) (x : Sums) (r : Nat) : Budget :=
  ⟨(slotsF H - tipsL H) - x.int, tipsL H - x.tip, x.cnt, phi H x r⟩

theorem ok_least (H : Nat) (x : Sums) (r : Nat) : OK H x r (least H x r) :=
  ⟨rfl, rfl, rfl, le_rfl⟩

variable {H : Nat} {x y : Sums} {r r' n : Nat} {b : Budget}


theorem spend_plain (ok : OK H x r b) (int : y.int = x.int) (tip : y.tip = x.tip)
    (cnt : y.cnt = x.cnt) (pay : n + phi H y r' ≤ phi H x r) :
    Spend b (Ticket.plain.fee n) (least H y r') := by
  obtain ⟨hp, hm, ho, hw⟩ := ok
  constructor <;> simp only [Ticket.fee, least] <;> omega


theorem spend_pair (ok : OK H x r b) (int : y.int = x.int + 1)
    (room : y.int ≤ slotsF H - tipsL H) (tip : y.tip = x.tip)
    (cnt : y.cnt = x.cnt) (pay : n + phi H y r' ≤ phi H x r) :
    Spend b (Ticket.pair.fee n) (least H y r') := by
  obtain ⟨hp, hm, ho, hw⟩ := ok
  constructor <;> simp only [Ticket.fee, least] <;> omega


theorem spend_menu (ok : OK H x r b) (int : y.int = x.int) (tip : y.tip = x.tip + 1)
    (room : y.tip ≤ tipsL H) (cnt : y.cnt = x.cnt) (pay : n + phi H y r' ≤ phi H x r) :
    Spend b (Ticket.menu.fee n) (least H y r') := by
  obtain ⟨hp, hm, ho, hw⟩ := ok
  constructor <;> simp only [Ticket.fee, least] <;> omega


theorem offer_premises {s : MachineState} (ok : OK H x r b)
    (cnt : x.cnt = (count s).toNat) (padEq : x.pad = pad s) :
    b.offers = (count s).toNat ∧ credit s ≤ b.ordinary := by
  obtain ⟨_, _, ho, hw⟩ := ok
  refine ⟨ho.trans cnt, ?_⟩
  unfold phi at hw
  unfold credit
  omega



theorem offer_resume {s t : MachineState} {v : BitVec 256} (ok : OK H x r b)
    (cnt : x.cnt = (count s).toNat) (padEq : x.pad = pad s)
    (int : y.int = x.int) (tip : y.tip = x.tip) (q : y.q = x.q) (tw : y.tw = x.tw)
    (idx : y.idx = x.idx) (cnt' : y.cnt = (count t).toNat) (pad' : y.pad = pad t)
    (next : (count t).toNat + 1 = (count s).toNat)
    (paid : offerCost s v + 56 + credit t = credit s) (raise : r' ≤ r + 56) :
    OK H y r' (afterOffer b s v) := by
  obtain ⟨hp, hm, ho, hw⟩ := ok
  unfold credit at paid
  simp only [OK, afterOffer, phi] at hw ⊢
  generalize (count s).toNat = cs at *
  generalize (count t).toNat = ct at *
  generalize pad s = ps at *
  generalize pad t = pt at *
  generalize offerCost s v = oc at *
  exact ⟨by rw [hp, int], by rw [hm, tip], by omega, by omega⟩
end

section
open ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.Scan.Stores.Owner
open Signer.Scan.Stores.Owner.LogRows (childLayout)
open Signer.Scan.Stores.OwnerOffer (count)
open LogHeads.Bucket.Site.ChildInsert (slotsF tipsL testsQ probesT)
open Finset
def usage (h : Height) (a : Account) (s : MachineState) : Sums :=
  ⟨∑ r ∈ Ico 2 h.count, a.c r, ∑ r ∈ Ico h.count (2*h.count), a.c r,
    ∑ r ∈ Ico 2 h.count, a.swept r, ∑ r ∈ Ico 4 (2*h.count), twins (a.c r),
    a.c 2 + a.c 3, (count s).toNat, pad s⟩

variable {h : Height} {a : Account} {s t : MachineState} {r v : Nat}

theorem twins_mono {n m : Nat} (le : n ≤ m) : twins n ≤ twins m :=
  Nat.div_le_div_right (Nat.mul_le_mul le (Nat.sub_le_sub_right le 1))


theorem cap_sum (h : Height) {i k : Nat} (lo : 2 ≤ i) (le : i ≤ k) :
    ∑ r ∈ Ico i k, (childLayout h).cap r =
      (childLayout h).prior k - (childLayout h).prior i := by
  induction k, le using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [sum_Ico_succ_top hk, ih, (childLayout h).step k (by omega)]
    have := (childLayout h).step
    have mono : (childLayout h).prior i ≤ (childLayout h).prior k := by
      clear ih
      induction k, hk using Nat.le_induction with
      | base => exact le_rfl
      | succ k hk ih => rw [(childLayout h).step k (by omega)]; omega
    omega

theorem internal_total (h : Height) :
    ∑ r ∈ Ico 2 h.count, (childLayout h).cap r = slotsF h.value.toNat - tipsL h.value.toNat := by
  rw [cap_sum h le_rfl (by cases h <;> decide)]
  cases h <;> rfl

theorem tip_total (h : Height) :
    ∑ r ∈ Ico h.count (2*h.count), (childLayout h).cap r = tipsL h.value.toNat := by
  rw [cap_sum h (by cases h <;> decide) (by omega)]
  cases h <;> rfl

theorem tests_total (h : Height) :
    ∑ r ∈ Ico 2 h.count, (childLayout h).cap (2*r) * (childLayout h).cap (2*r) =
      testsQ h.value.toNat := by
  cases h <;> decide

theorem probes_total (h : Height) :
    ∑ r ∈ Ico 4 (2*h.count), twins ((childLayout h).cap r) ≤ probesT h.value.toNat := by
  cases h <;> decide

theorem root_caps (h : Height) :
    (childLayout h).cap 2 = 12250 ∧ (childLayout h).cap 3 = 12250 := by
  cases h <;> exact ⟨rfl, rfl⟩

theorem sum_bump (S : Finset Nat) (a : Account) (r : Nat) :
    ∑ x ∈ S, (a.bump r).c x = ∑ x ∈ S, a.c x + if r ∈ S then 1 else 0 := by
  have : ∀ x ∈ S, (a.bump r).c x = a.c x + if r = x then 1 else 0 := by
    intro x _
    simp only [Account.bump]
    by_cases e : r = x
    · subst e; rw [if_pos rfl, if_pos rfl]
    · rw [if_neg (Ne.symm e), if_neg e, Nat.add_zero]
  rw [sum_congr rfl this, sum_add_distrib, sum_ite_eq]

theorem sum_twins_bump (S : Finset Nat) (a : Account) (r : Nat) :
    ∑ x ∈ S, twins ((a.bump r).c x) = ∑ x ∈ S, twins (a.c x) + if r ∈ S then a.c r else 0 := by
  have : ∀ x ∈ S, twins ((a.bump r).c x) = twins (a.c x) + if r = x then a.c r else 0 := by
    intro x _
    simp only [Account.bump]
    split_ifs with e1 e2 e2
    · subst e1; exact twins_step _
    · exact absurd e1.symm e2
    · exact absurd e2.symm e1
    · simp
  rw [sum_congr rfl this, sum_add_distrib, sum_ite_eq]

theorem sum_scan (S : Finset Nat) (a : Account) (r v : Nat) :
    ∑ x ∈ S, (a.scan r v).swept x = ∑ x ∈ S, a.swept x + if r ∈ S then v else 0 := by
  have : ∀ x ∈ S, (a.scan r v).swept x = a.swept x + if r = x then v else 0 := by
    intro x _
    simp only [Account.scan]
    by_cases e : r = x
    · subst e; rw [if_pos rfl, if_pos rfl]
    · rw [if_neg (Ne.symm e), if_neg e, Nat.add_zero]
  rw [sum_congr rfl this, sum_add_distrib, sum_ite_eq]


theorem usage_bump_internal (lo : 2 ≤ r) (hi : r < h.count) :
    (usage h (a.bump r) t).int = (usage h a s).int + 1 ∧
    (usage h (a.bump r) t).tip = (usage h a s).tip ∧
    (usage h (a.bump r) t).q = (usage h a s).q ∧
    (usage h (a.bump r) t).tw = (usage h a s).tw + (if 4 ≤ r then a.c r else 0) ∧
    (usage h (a.bump r) t).idx = (usage h a s).idx + (if r < 4 then 1 else 0) := by
  simp only [usage]
  refine ⟨?_, ?_, rfl, ?_, ?_⟩
  · rw [sum_bump, if_pos (mem_Ico.mpr ⟨lo, hi⟩)]
  · rw [sum_bump, if_neg (fun m => by have := mem_Ico.mp m; omega), Nat.add_zero]
  · rw [sum_twins_bump]
    by_cases f : 4 ≤ r
    · rw [if_pos (mem_Ico.mpr ⟨f, by omega⟩), if_pos f]
    · rw [if_neg (fun m => by have := mem_Ico.mp m; omega), if_neg f]
  · simp only [Account.bump]
    by_cases f : r < 4
    · rw [if_pos f]
      rcases (by omega : r = 2 ∨ r = 3) with e | e <;> subst e <;> simp <;> omega
    · rw [if_neg f, if_neg (by omega), if_neg (by omega)]
      rfl


theorem usage_bump_tip (lo : h.count ≤ r) (hi : r < 2*h.count) :
    (usage h (a.bump r) t).int = (usage h a s).int ∧
    (usage h (a.bump r) t).tip = (usage h a s).tip + 1 ∧
    (usage h (a.bump r) t).q = (usage h a s).q ∧
    (usage h (a.bump r) t).tw = (usage h a s).tw + a.c r ∧
    (usage h (a.bump r) t).idx = (usage h a s).idx := by
  have big : 16 ≤ h.count := by cases h <;> decide
  simp only [usage]
  refine ⟨?_, ?_, rfl, ?_, ?_⟩
  · rw [sum_bump, if_neg (fun m => by have := mem_Ico.mp m; omega), Nat.add_zero]
  · rw [sum_bump, if_pos (mem_Ico.mpr ⟨lo, hi⟩)]
  · rw [sum_twins_bump, if_pos (mem_Ico.mpr ⟨by omega, hi⟩)]
  · simp only [Account.bump]
    rw [if_neg (by omega), if_neg (by omega)]


theorem usage_scan (lo : 2 ≤ r) (hi : r < h.count) (v : Nat) :
    (usage h (a.scan r v) t).int = (usage h a s).int ∧
    (usage h (a.scan r v) t).tip = (usage h a s).tip ∧
    (usage h (a.scan r v) t).q = (usage h a s).q + v ∧
    (usage h (a.scan r v) t).tw = (usage h a s).tw ∧
    (usage h (a.scan r v) t).idx = (usage h a s).idx := by
  simp only [usage]
  refine ⟨rfl, rfl, ?_, rfl, rfl⟩
  rw [sum_scan, if_pos (mem_Ico.mpr ⟨lo, hi⟩)]


theorem usage_bounds (valid : Account.Valid h a) :
    (usage h a s).int ≤ slotsF h.value.toNat - tipsL h.value.toNat ∧
    (usage h a s).tip ≤ tipsL h.value.toNat ∧
    (usage h a s).q ≤ testsQ h.value.toNat ∧
    (usage h a s).tw ≤ probesT h.value.toNat ∧
    (usage h a s).idx ≤ 24500 := by
  have two : 2 < h.count := by cases h <;> decide
  simp only [usage]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← internal_total h]
    exact sum_le_sum fun r hr => by
      have := mem_Ico.mp hr; exact valid.cap r this.1 (by omega)
  · rw [← tip_total h]
    exact sum_le_sum fun r hr => by
      have := mem_Ico.mp hr
      have big : 16 ≤ h.count := by cases h <;> decide
      exact valid.cap r (by omega) this.2
  · rw [← tests_total h]
    exact sum_le_sum fun r hr => by
      have := mem_Ico.mp hr; exact valid.swept r this.1 this.2
  · refine le_trans (sum_le_sum fun r hr => ?_) (probes_total h)
    have := mem_Ico.mp hr
    exact twins_mono (valid.cap r (by omega) this.2)
  · have := valid.cap 2 le_rfl (by omega)
    have := valid.cap 3 (by decide) (by omega)
    have := root_caps h
    omega
end

section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.Scan.Stores.Owner
open Signer.Scan.Stores.Owner.LogRows (childLayout remaining)
open Signer.Scan.Stores.OwnerOffer (count)
open Signer.Scan.Attached.Route (height)
open LogHeads.Bucket.Site (ChildReady)
open LogHeads.Bucket.Site.ChildInsert (CacheOK Frozen)
open Uniform2752.Digest (Mark Place)
open Uniform2752.Loop (History)
open OwnerStart (Retry)
def ownerTree (p : Place) : Signer.Scan.Stores.OwnerOffer.Tree :=
  Signer.Scan.OwnerFinish.tree (Signer.Scan.PathWire.owner (Signer.Scan.PathWire.profile p))

theorem ownerTree_eq (p : Place) : ownerTree p = Heap.Seek.treeOf (height p) := by
  unfold ownerTree Signer.Scan.PathWire.owner Signer.Scan.PathWire.profile height
  simp only [Signer.Scan.Stores.profileNumber]
  by_cases a : p.2.1.val < 960 <;> by_cases b : p.2.2.2.val < 312 <;> simp [a, b] <;> rfl

theorem ownerTree_seek (p : Place) : (ownerTree p).seek = (height p).seek := by
  rw [ownerTree_eq]; exact Heap.Seek.tree_seek _

theorem ownerTree_link (p : Place) : (ownerTree p).link = (height p).link := by
  rw [ownerTree_eq]; exact Heap.Seek.tree_link _


def ownerTop (p : Place) : Nat :=
  Signer.Scan.OwnerPath.top (Signer.Scan.PathWire.owner (Signer.Scan.PathWire.profile p))


def RowUsed (h : Height) (c : Nat → Nat) (r : Nat) (x : Word) : Prop :=
  ∃ m, m < c r ∧ m < (childLayout h).cap r ∧ x.toNat = (childLayout h).slot r m


inductive Cut where
  | rootFresh (step : Nat)
  | rootPending (step : Nat) (xs : List Word) (e : Word)
  | atOffer (step : Nat) (xs : List Word) (e : Word)
  | back (r depth step : Nat)
  | seek (r depth : Nat)
  | tip (r depth : Nat)
  | down (r depth step : Nat)
  | scan (r depth step off : Nat) (cur : Word)
  | pair (r depth step off : Nat)

def Cut.phase : Cut → Phase
  | .rootFresh .. => .rootFresh
  | .rootPending .. => .rootPending
  | .atOffer .. => .atOffer
  | .back 1 .. => .rootBack
  | .back .. => .back
  | .seek .. => .seek
  | .tip .. => .tip
  | .down .. => .down
  | .scan .. => .scan
  | .pair .. => .pair


def Cut.depth : Cut → Nat
  | .back _ d _ => d
  | .seek _ d => d+1
  | .tip _ d => d+1
  | .down _ d _ => d+1
  | .scan _ d _ _ _ => d+1
  | .pair _ d _ _ => d+1
  | _ => 0

def Cut.isOffer : Cut → Bool
  | .atOffer .. => true
  | _ => false

structure TreeRegs (u : MachineState) : Prop where
  ready : ChildReady u
  ctrl : u.getReg .x3 = 0x100000
  root : u.getReg .x6 = 0x101040
  mode : u.getReg .x7 = 0

structure OfferRegs (t₀ u : MachineState) : Prop where
  stack : u.getReg .x2 = 0x18d0
  ctrl : u.getReg .x3 = 0x100000
  node : u.getReg .x4 = 0x101040
  root : u.getReg .x6 = 0x101040
  mode : u.getReg .x7 = 0
  radix : u.getReg .x27 = 131
  posSave : u.getMem 0x100008 = t₀.getMem 4320

structure Retained (z tree : MachineState) (h : Hash) (mark : Mark) (fs : History Place)
    (i j : Nat) (p : Place) (t₀ u : MachineState) : Prop where
  retry : Retry z tree h mark fs i j p u
  link : u.getMem 0x100000 = (ownerTree p).link
  header : Signer.Scan.PathWire.Header u
  row : ∃ n, u.getMem 4368 = Signer.Scan.HT3.word n
  path : u.getMem 0x1908 =
    Signer.Scan.HT3.dst (Signer.Scan.PathWire.ownerStart (Signer.Scan.PathWire.profile p))
  offers : Signer.OfferZero.Table u
  pos : u.getMem 4320 = t₀.getMem 4320
  padLt : pad u < 14

structure Physical (h : Height) (q : Hash) (t₀ : MachineState) (a : Account)
    (u : MachineState) : Prop where
  valid : Account.Valid h a
  store : Store h u a.c
  heads2 : ∃ ps ends, Heads u (LogHeads.Bucket.Site.head ((childLayout h).limit 2))
    (RowUsed h a.c 2) ps ends
  heads3 : ∃ ps ends, Heads u (LogHeads.Bucket.Site.head ((childLayout h).limit 3))
    (RowUsed h a.c 3) ps ends
  cache : CacheOK q t₀ u
  frozen : Frozen t₀ u


def At (h : Height) (l : Signer.Scan.Stores.OwnerOffer.Tree) (top : Nat) (a : Account)
    (u : MachineState) : Cut → Prop
  | .rootFresh step => AllRows h a u ∧ u.pc = l.seek ∧
      LogHeads.FreshDraw.RootFresh u 0x101040 step ∧ Lengths a 1 step 0
  | .rootPending step xs e => AllRows h a u ∧ u.pc = l.seek ∧ u.getReg .x4 = 0x101040 ∧
      LogHeads.FreshDraw.RootState u 0x101040 step ∧ Lengths a 1 step 1 ∧
      LogHeads.Scan.Held u (RowUsed h a.c (peer 1 step)) xs e
  | .atOffer step xs e => AllRows h a u ∧ u.pc = l.base ∧
      LogHeads.FreshDraw.RootState u 0x101040 step ∧ Lengths a 1 step 1 ∧
      LogHeads.Scan.Held u (RowUsed h a.c (peer 1 step)) xs e ∧
      AtDepth (childLayout h) a.c (remaining h) top (u.getReg .x17) ∧
      AtDepth (childLayout h) a.c (remaining h) top (u.getReg .x18)
  | .back r depth step => Stack h a u r depth ∧ Others h a u r ∧
      u.pc = TopSeek.loc l.seek 18 ∧ u.getReg .x4 = framePtr (supplier r step) ∧
      1 ≤ r ∧ r < h.count ∧ Control u r step 0 ∧ Lengths a r step 1 ∧
      (2 ≤ r → a.swept r = tested step 0 ∧ a.c r < (childLayout h).cap r) ∧
      (r = 1 → ∃ b : Fin 128, LogHeads.Append.pointer u
        (BitVec.ofNat 64 ((childLayout h).slot (supplier 1 step) (step/2)) + 24) =
          BitVec.ofNat 64 b.val)
  | .seek r depth => Stack h a u r (depth+1) ∧ AllRows h a u ∧ u.pc = l.seek ∧
      u.getReg .x4 = framePtr r
  | .tip r depth => Stack h a u r (depth+1) ∧ AllRows h a u ∧
      u.pc = TopSeek.loc l.seek 65 ∧ u.getReg .x4 = framePtr r ∧
      h.count ≤ r ∧ r < 2*h.count ∧ a.c r < (childLayout h).cap r
  | .down r depth step => Stack h a u r (depth+1) ∧ AllRows h a u ∧ u.pc = l.seek ∧
      u.getReg .x4 = framePtr r ∧ 2 ≤ r ∧ r < h.count ∧
      a.c r < (childLayout h).cap r ∧ Idle a u r step
  | .scan r depth step off cur => Stack h a u r (depth+1) ∧ Others h a u r ∧
      u.pc = TopSeek.loc l.seek 24 ∧ 2 ≤ r ∧ r < h.count ∧
      a.c r < (childLayout h).cap r ∧ Scanning a u r step off cur ∧
      ∃ v, Lazy.Row v r step off ∧ Lazy.AtRow (Lazy.siteHeight l) v u r step off
  | .pair r depth _ _ => Stack h a u r (depth+1) ∧ Others h a u r ∧
      u.pc = TopSeek.loc l.seek 90 ∧ u.getReg .x4 = framePtr r ∧ 2 ≤ r ∧ r < h.count ∧
      a.c r < (childLayout h).cap r ∧ Rest h a u r ∧
      AtDepth (childLayout h) a.c (remaining h) (remaining h r - 1) (u.getReg .x17) ∧
      AtDepth (childLayout h) a.c (remaining h) (remaining h r - 1) (u.getReg .x18)


def LiveAt (z tree : MachineState) (q : Hash) (mark : Mark) (fs : History Place)
    (i j : Nat) (p : Place) (t₀ : MachineState) : Live := fun b u =>
  ∃ (a : Account) (x : Cut),
    Physical (height p) q t₀ a u ∧ Retained z tree q mark fs i j p t₀ u ∧
    (if x.isOffer then OfferRegs t₀ u else TreeRegs u) ∧
    At (height p) (ownerTree p) (ownerTop p) a u x ∧
    OK (height p).value.toNat (usage (height p) a u)
      (reserve (height p).value.toNat x.depth x.phase) b
end

end Alias29.U2752.LogCap.OwnerWalk
