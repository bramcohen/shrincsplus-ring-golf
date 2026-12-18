import Uniform2754ChainRepairLate
import Alias29PinEndTable
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}

namespace Coins
open PhysicalRanks Paired
variable {q z : ℕ} {i : Fin n} {b : Bucket n} {t : ℕ} {v : DrawRanks n}
    {r : Draw n} {T U : Finset (Fin n)} {e : Plan.Key n}

def awake (w : Contacts.Path) (a : Fin n → Contacts.Path) (i : Fin n) :=
  ∃ d : Fin 8, Reentry.event (a i) w (36+d.val) ≠ .silent

structure Finish (w : Contacts.Path) (a : Fin n → Contacts.Path) (v : DrawRanks n)
    (T : Finset (Fin n)) (l : Rows (Fin n)) (f : Fin 4 → Fin n) : Prop where
  layout : pattern l ∈ Reentry.Partial.layouts (Reentry.Partial.counts l)
  keys : Function.Injective (fun x : Slot l => (item l x).key)
  gaps : ∀ d, Reentry.Partial.counts l d=0 ↔ heard a w v T (36+d.val)
  markers : ∀ d,∀ m∈l d,m.i ≤ 8-d.val ∧ m.x≤ size m.i/2 ∧
      markAt (a m.key) w (36+d.val) m.i m.x
  marked : ∀ d,∀ m∈l d,m.key∈T
  active : ∀ i∈T, awake w a i ∨ (∃ d,∃ m∈l d,m.key=i) ∨ ∃ d,f d=i
  team : ∀ d,f d∈T ∧ Masks.supplies (endAt (a (f d)) (column (v.2 (f d)))) (endAt w (column v.1)) d

theorem finishRows {l : Rows (Fin n)} {f : Fin 4 → Fin n}
    (rows : exactRows (Event.path k ∘ b) (Event.path k x) (Wide.Repair.ranks b x) l)
    (m : ∀ d, Masks.supplies (Event.terminal k (b (f d))) (Event.terminal k x) d)
    (pick : T=univ.filter (Plan.selected36 k x b l f))
    {a : Fin n → Contacts.Path} {w : Contacts.Path}
    (lo : B≤36)
    (u : sameLate (B/4) x.2 v.1)
    (data : ∀ j∈T, sameLate (B/4) (b j).2 (v.2 j) ∧
      ∃ s, Pairing B ((Event.path k x).site B) (Event.path k (b j)) (Event.path k x) (a j) w s) :
    Finish w a v T l f := by
  have sub (i) (p : Plan.selected36 k x b l f i) : i∈T :=
    pick.symm ▸ mem_filter.mpr ⟨mem_univ _,p⟩
  have seen (d) (t) (j : t∈l d) : t.key∈T := sub _ (Or.inr (Or.inl ⟨_,_,j,rfl⟩))
  have exactSlot (d : Fin 8) (i) (j : i∈T) :
      sends (a i) w (36+d.val) (digit v.1 (36+d.val)) (digit (v.2 i) (36+d.val)) ↔
      sends (Event.path k (b i)) (Event.path k x) (36+d.val)
        (Event.digits x (36+d.val)) (Event.digits (b i) (36+d.val)) := by
    obtain ⟨z,_,p⟩ := data _ j
    rw [sends,sends,p.eventEq (by omega) (by omega),laterDigit u (by omega),laterDigit z (by omega)]
  refine ⟨rows.layout.1,rows.keys,?_,?_,seen,?_,?_⟩
  · intro d
    rw [rows.layout.2,covered_iff]
    constructor
    · rintro ⟨i,p⟩
      have k : i∈T := sub i (Or.inl ⟨d,by
        intro h
        rw [sends,h] at p
        exact Nat.not_lt_zero _ p⟩)
      exact ⟨i,k,(exactSlot d i k).mpr p⟩
    rintro ⟨i,j,p⟩
    exact ⟨i,(exactSlot d i j).mp p⟩
  · intro d t j
    rcases rows d with h|h
    · rw [h.2] at j;contradiction
    obtain ⟨l,r,g⟩ := halfSmall h.2 j
    obtain ⟨_,_,p⟩ := data _ (seen _ _ j)
    have := size_pos t.i
    exact ⟨l,g,p.marker (by omega) (by omega) r (by omega)⟩
  · intro i p
    obtain ⟨_,_,h⟩ := data _ p
    rcases (mem_filter.mp (show i∈univ.filter (Plan.selected36 k x b l f) by rwa [←pick])).2 with
      ⟨d,g⟩|m
    · exact Or.inl ⟨d,by rwa [h.eventEq (by omega) (by omega)]⟩
    exact Or.inr m
  intro d
  have j : f d ∈ T := sub _ (Or.inr (Or.inr ⟨d,rfl⟩))
  obtain ⟨r,_,p⟩ := data _ j
  exact ⟨j,by rw [columnEq r,columnEq u,p.guardEq];exact m d⟩

theorem terminal (l : B=28 ∨ B=32) (fit : viable q z B k x b e.1)
    (u : U=used B k x b T e.1) (p : Plan.pinned36 k x b T)
    (y : e.2.1.1=readBits x B (46-B))
    (t : sameLate (B/4) x.2 v.1)
    (ch : ∀ i∈U, sameLate (B/4) (b i).2 (v.2 i) ∧ Timing.chosen k B x b e.1 i (e.2.1.2 i))
    (scoreOne : score U e.2.1 r=1) :
    ∃ L f, Finish (target B r) (wire B r e) v T L f := by
  obtain ⟨L,f,h,m,w⟩ := p
  refine ⟨L,f,finishRows h m w (by omega) t ?_⟩
  intro i j
  have hi : i∈U := by rw [u]; exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl j)))
  have d := seen (ne_zero_of_eq_one scoreOne)
  exact ⟨(ch i hi).1,_,pairing (r:=r) l fit (ch i hi).2 (d.2 i hi) (y ▸ d.1)⟩
#print axioms terminal
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

