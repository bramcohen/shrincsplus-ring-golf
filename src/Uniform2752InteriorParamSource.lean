import Uniform2752InteriorParamFamily
import Uniform2752InteriorFoldNear
import Uniform2752InteriorFoldDom
import Uniform2752InteriorBandRequired
import Uniform2752InteriorFoldBooks
import Uniform2752InteriorBandTariffCheck
import Uniform2752InteriorFoldGuardMask
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
noncomputable section
open Finset Contacts Paths Batch Helpers Contacts.Sieve.Large
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

theorem siblingImpossible (x y : Nat) (b : Bool) (hx : x < 256) (hy : y < 1024) :
    let s : Int := ((2*x+b.toNat)%2049 : Nat)
    (if b then 2*s-y+(2-1) else (y : Int)-2*s)%2049 ≠ 1025%2049 := by
  have lt : 2*x+b.toNat < 2049 := by cases b <;> simp <;> omega
  rw [Nat.mod_eq_of_lt lt]
  have avoid (z : Int) (lo : -1023 ≤ z) (hi : z ≤ 1023) : z%2049 ≠ 1025%2049 := by
    rcases Int.le_total 0 z with h|h
    · rw [Int.emod_eq_of_lt h (by omega)]
      omega
    by_cases e : z = 0
    · rw [e]; decide
    rw [← Int.add_emod_right z 2049,Int.emod_eq_of_lt (by omega) (by omega)]
    omega
  apply avoid <;> cases b <;> simp only [Bool.toNat_false,Bool.toNat_true,Bool.false_eq_true,if_false,if_true] <;> omega

variable {k : Fin 3} {q j : ℕ} {a : Bucket q} {r : Ticket}

def firstPool (k : Fin 3) (a : Bucket q) (r : Ticket) (j : ℕ) :=
  pool (Near.frame (Event.path k r) j) (Event.tapes k a) (j+1)

theorem firstLimit {A : Finset Arc} (sub : A ⊆ firstPool k a r j)
    (hit : ordered A ∈ triples) : 5-k.val ≤ j := by
  have mem : (1,1) ∈ ordered A := by
    have all : ∀ xs ∈ triples, (1,1) ∈ xs := by decide +kernel
    exact all _ hit
  have seen := sub (mem_ordered.mp mem)
  obtain ⟨l,mark⟩ := (mem_filter.mp seen).2
  by_contra bad
  have bound (x : Ticket) (t n : ℕ) (small : k.val+t ≤ n) :
      site k x t < 16*2^n := by
    have h := site_lt k x t
    rw [mul_assoc,← pow_add] at h
    exact h.trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) small))
  have hx : site k r j < 256 := bound r j 4 (by omega)
  have hy : site k (a l) (j+2) < 1024 := bound (a l) (j+2) 6 (by omega)
  exact siblingImpossible _ _ (!((Event.path k r).dir j)) hx hy mark.2.2

def thinned (k : Fin 3) (a : Bucket q) (r : Ticket) (j : ℕ) :=
  (minimal_exists (firstPool k a r j)).choose

theorem firstProfile (deep : deepAt j k q a r) : Profile.Valid (thinned k a r j) := by
  obtain ⟨sub,_,minimal⟩ := (minimal_exists (firstPool k a r j)).choose_spec
  have zero : SingleZero (firstPool k a r j) :=
    single_zero (f := Near.frame (Event.path k r) j) rfl deep.2.2.2.1
  exact ⟨minimal,fun _ hx => (mem_filter.mp (sub hx)).1,
    fun x hx y hy => zero x (sub hx) y (sub hy)⟩
end
noncomputable section
open Finset Contacts Paths Batch Contacts.Cover Contacts.Sieve.Large
open Uniform2752InteriorBandTariffCheck (TK)
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

variable {k : Fin 3} {q : ℕ}

def leftAt (q t : ℕ) :=
  (Wave.coverage q Wave.cap28 (Wave.Books.uOf q) (Wave.Books.dOf q)).getD t 0

def CompleteAt (q : ℕ) :=
  ∀ t < 36, Sieve.Later.Words.complete TK q (leftAt q t) = true

def bookSlot (q : ℕ) (w : Path) (j : ℕ) (free : Option (Fin 44))
    (reverse : Fin 44 → Bool) (t : Fin 44) : SlotData where
  j := j
  free := free = some t
  frame := ⟨outer w t.val, reverse t⟩
  side := 1 - (w.dir 43).toNat
  K := TK
  left := leftAt q t.val

def firstBudget (q : ℕ) (A : Finset Arc) :=
  Sieve.Small.FirstLists.required (Wave.Books.capsOf q) q A

def clipped (price requested : ℕ) := min requested (min 28 ((price+7)/8))

theorem clippedLegal (price requested : ℕ) :
    clipped price requested ≤ 28 ∧
      (clipped price requested = 0 ∨ 8 * (clipped price requested-1) < price) := by
  unfold clipped
  omega

theorem clippedExact {price requested : ℕ} (short : requested ≤ 28)
    (legal : requested = 0 ∨ 8 * (requested-1) < price) :
    clipped price requested = requested := by
  unfold clipped
  omega

theorem bookFirst (lo : 4 ≤ q) (hi : q ≤ 28) {a : Bucket q} {r : Ticket}
    {d : Recipe k q} (deep : deepAt d.raw.date.val k q a r)
    (frame : d.firstFrame = Near.frame (Event.path k r) d.raw.date.val)
    (arcs : d.raw.largeArcs = thinned k a r d.raw.date.val)
    (caps : d.knownCap = Wave.Books.capsOf q)
    (price : d.budget = firstBudget q d.raw.largeArcs)
    (len : ∃ n, d.length = clipped d.budget n) : d.FirstFacts a r := by
  obtain ⟨n,hn⟩ := len
  have legal := clippedLegal d.budget n
  rw [← hn] at legal
  obtain ⟨valid,book⟩ := Wave.Books.valid_book q lo hi
  have prof : Profile.Valid d.raw.largeArcs := by rw [arcs]; exact firstProfile deep
  -- The cap below must be the book's cap on the actual tapes.
  refine ⟨by rw [frame] <;> rfl,?_,?_,?_,legal.1,legal.2⟩
  · intro s hs endAt
    rw [caps]
    exact Wave.bookCaps_caps (Event.tapes k a) valid book s hs (by omega)
  · rw [arcs,frame]
    exact (minimal_exists (firstPool k a r d.raw.date.val)).choose_spec.2.1
  · rw [price,caps,Fintype.card_fin]
    exact Sieve.Small.FirstLists.required_le _ hi prof

theorem bookSlotFacts (lo : 4 ≤ q) (hi : q ≤ 28) (ok : CompleteAt q)
    {a : Bucket q} {r : Ticket} {d : Recipe k q}
    (deep : deepAt d.raw.date.val k q a r) (free : Option (Fin 44))
    (reverse : Fin 44 → Bool)
    (slots : d.slot = bookSlot q (Event.path k r) d.raw.date.val free reverse)
    (t : Fin 44) : d.SlotFacts a r t := by
  obtain ⟨valid,book⟩ := Wave.Books.valid_book q lo hi
  constructor
  · rw [slots] <;> rfl
  · rw [slots] <;> rfl
  · rw [slots]; exact Nat.sub_le _ _
  · intro p w s _ ht un nD nO
    unfold s
    rw [slots]
    exact ⟨by decide,ok _ ht,occupied_coverage p w _ _ _ ht (deep.1.1 _ t.isLt)
      un nD nO _ rfl valid book⟩
end
noncomputable section
open Finset Contacts Paths Batch Contacts.Cover Contacts.Sieve.Large
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 20000

variable {k : Fin 3} {q : ℕ}

def failureDate (k : Fin 3) (a : Bucket q) (r : Ticket) : Fin 28 :=
  ⟨deepDate k a r, by
    by_cases e : interiorD k q a r
    · exact Nat.lt_succ_of_le (deepDate_spec k a r e).2.1
    · simp [deepDate,e]⟩

def unresolved (k : Fin 3) (a : Bucket q) (r : Ticket) (t : ℕ) : Bool :=
  decide (Unres (Event.tapes k a) (Event.path k r) (Event.digits ∘ a) (Event.digits r) t)

def physicalMask (k : Fin 3) (a : Bucket q) (r : Ticket) (b : Fin 11) : Fin 16 :=
  let u := fun i => unresolved k a r (4*b.val+i)
  ⟨GuardMask.bits (u 0) (u 1) (u 2) (u 3),GuardMask.bits_lt _ _ _ _⟩

theorem physicalBit (k : Fin 3) (a : Bucket q) (r : Ticket) (b : Fin 11) (i : Fin 4) :
    (physicalMask k a r b).val.testBit i.val = unresolved k a r (4*b.val+i.val) := by
  unfold physicalMask
  dsimp only
  rw [GuardMask.testBit_bits]
  fin_cases i <;> rfl

theorem failureBit {a : Bucket q} {r : Ticket} (e : interiorD k q a r) :
    let j := (failureDate k a r).val
    ∀ b : Fin 11, b.val = j/4 → (physicalMask k a r b).val.testBit (j%4) = true := by
  intro j b hb
  have u := physicalBit k a r b ⟨j%4,by omega⟩
  change (physicalMask k a r b).val.testBit (j%4) = unresolved k a r (4*b.val+j%4) at u
  rw [u,show 4*b.val+j%4 = j by omega]
  exact decide_eq_true (unres_at_first _ _ _ _ _ (deepDate_spec k a r e).2.2.2)

def noLabels {m : ℕ} {α : Type} [DecidableEq α] [Fintype α] : InjTuple m α :=
  ⟨⟨0,Nat.zero_lt_succ m⟩,Fin.elim0,fun i => Fin.elim0 i⟩

structure Placement (q : ℕ) where
  free : Option (Fin 44)
  nearCase : Fin 11
  forced : Option (Fin 44 × Fin q)
  reverse : Fin 44 → Bool
  witness : Choice q → ReqSite → Option (Fin q)

def onTape (k : Fin 3) (a : Bucket q) (r : Ticket) (L : Placement q)
    (menu : Finset Arc → ℕ) : Recipe k q :=
  let j := failureDate k a r
  let A := thinned k a r j.val
  let budget := firstBudget q A
  { raw := ⟨j,decide (ordered A ∈ triples),∅,fun _ => 0,fun _ => 0,
      physicalMask k a r,fun _ => noLabels,L.forced,A,noLabels,L.nearCase,
      fun _ => .unit,fun _ => none,noLabels⟩
    wit := L.witness
    firstFrame := Near.frame (Event.path k r) j.val
    knownCap := Wave.Books.capsOf q
    budget := budget
    length := clipped budget (menu A)
    slot := bookSlot q (Event.path k r) j.val L.free L.reverse }

theorem tapeFacts (lo : 4 ≤ q) (hi : q ≤ 28) (ok : CompleteAt q)
    {a : Bucket q} {r : Ticket} (e : interiorD k q a r)
    (L : Placement q) (menu : Finset Arc → ℕ) : (onTape k a r L menu).Facts a r := by
  obtain ⟨one,_,deep⟩ := deepDate_spec k a r e
  refine ⟨deep,?_,?_,?_⟩
  · change (if decide (ordered (thinned k a r (deepDate k a r)) ∈ triples)
      then 5-k.val else 1) ≤ deepDate k a r
    split
    · rename_i triple
      exact firstLimit (minimal_exists (firstPool k a r (deepDate k a r))).choose_spec.1
        (of_decide_eq_true triple)
    · exact one
  · intro _
    exact bookFirst lo hi deep rfl rfl rfl rfl ⟨menu (thinned k a r (deepDate k a r)),rfl⟩
  · exact bookSlotFacts lo hi ok deep L.free L.reverse rfl

def tapeSource (k : Fin 3) (lo : 4 ≤ q) (hi : q ≤ 28) (ok : CompleteAt q)
    (place : Bucket q → Ticket → Placement q)
    (menu : Finset Arc → ℕ) : Source k q where
  size := hi
  get a r := onTape k a r (place a r) menu
  facts a r e _ := tapeFacts lo hi ok e (place a r) menu
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
