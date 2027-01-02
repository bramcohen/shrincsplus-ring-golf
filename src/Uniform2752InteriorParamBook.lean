import Uniform2752InteriorParamTriple
import Uniform2752InteriorFoldBooks
import Uniform2752InteriorBandTariffCheck

/-! First menu and slot data from the physical book. See InteriorSeeded2752. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Finset Contacts Paths Batch Contacts.Cover Contacts.Sieve.Large
open Uniform2752InteriorBandTariffCheck (TK)
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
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

#print axioms clippedLegal
#print axioms clippedExact
#print axioms bookFirst
#print axioms bookSlotFacts
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
