import Uniform2754IncompleteD1Catalog
import Uniform2754IncompleteD1Count
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
set_option Elab.async false
open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Stem.D1
open _root_.Uniform2754.D1 (Item Checked)
open Layout.Backward
variable {m q L h c : ℕ}

def applies (m L h c : ℕ) (a : Item) :=
  a.L = L ∧ a.age ≤ m ∧ h ≤ a.h ∧ c ≤ a.cap

def cost (M : ℕ → ℚ≥0) (q c : ℕ) (a : Item) : ℚ≥0 :=
  (a.amount:ℚ≥0) / (2^a.bits)^2 * premium M q c ((a.price:ℚ≥0)/1000)

theorem available (lo : 1 ≤ L) (hi : L ≤ 6)
    (ht : h ≤ 10-Nat.clog 2 L) (cap : c ≤ 28) (m : ℕ) :
    ∃ a ∈ _root_.Uniform2754.D1.prices, applies m L h c a := by
  obtain ⟨a,mem,ok⟩ := List.any_eq_true.mp (_root_.Uniform2754.D1.coverage L lo hi)
  simp only [Bool.and_eq_true,beq_iff_eq] at ok
  exact ⟨a,mem,ok.1.1.1,by omega,by omega,by omega⟩

theorem priced {a : Item} (ok : a.ok) (fit : applies m L h c a)
    (width : (L:ℤ)*size h ≤ 2048) (q : ℕ) :
    ∃ x : Charge m q L h c, ∀ M, x.bill M = cost M q c a := by
  obtain ⟨rfl,age,ht,cap⟩ := fit
  unfold Item.ok at ok
  cases e : a.top with
  | none =>
    rw [e] at ok
    let key : _root_.Uniform2754.SideEval.Key a.age a.L a.h a.cap :=
      ⟨a.price,a.bits,a.amount,ok.1,ok.2.1,ok.2.2.1,ok.2.2.2⟩
    exact ⟨rated (Tariff.scalar key) age ht cap width,fun _ => rfl⟩
  | some top =>
    rw [e] at ok
    refine ⟨rated (Tariff.mixed ok.1) age ht cap width,fun M => ?_⟩
    unfold cost
    conv_rhs => rw [ok.2]
    rfl

local instance itemDec : DecidableEq Item := Classical.typeDecidableEq _
local instance fitDec (m L h c : ℕ) : DecidablePred (applies m L h c) :=
  fun _ => Classical.propDecidable _

def options (m L h c : ℕ) := _root_.Uniform2754.D1.prices.toFinset.filter (applies m L h c)

theorem cheapest (book : Checked _root_.Uniform2754.D1.prices) (M : ℕ → ℚ≥0) (lo : 1 ≤ L) (hi : L ≤ 6)
    (ht : h ≤ 10-Nat.clog 2 L) (cap : c ≤ 28) (width : (L:ℤ)*size h ≤ 2048) (m q : ℕ) :
    ∃ x : Charge m q L h c, ∀ a ∈ _root_.Uniform2754.D1.prices, applies m L h c a → x.bill M ≤ cost M q c a := by
  obtain ⟨a,mem,fit⟩ := available lo hi ht cap m
  have ne : (options m L h c).Nonempty := ⟨a,mem_filter.mpr ⟨List.mem_toFinset.mpr mem,fit⟩⟩
  obtain ⟨b,hb,best⟩ := exists_min_image _ (cost M q c) ne
  obtain ⟨bm,bf⟩ := mem_filter.mp hb
  obtain ⟨x,bill⟩ := priced (book.get (List.mem_toFinset.mp bm)) bf width q
  refine ⟨x,fun e he ok => ?_⟩
  rw [bill]
  exact best e (mem_filter.mpr ⟨List.mem_toFinset.mpr he,ok⟩)

#print axioms priced
#print axioms cheapest
end Stem.D1
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
