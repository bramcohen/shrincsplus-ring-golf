import Uniform2754ChainRepairSettlement
import Uniform2754ChainRepairReleased
import Uniform2754ChainRepairHandoff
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
open Paired
inductive Credit where
  | fresh
  | center (M : ℚ)
  | gone (d : ℕ) (M : ℚ)
  | pin (s : ℕ) (t : Wide.Ticket) (M : ℚ)

namespace Credit
variable {S D : Finset Seed} {d : ℕ} {M : ℚ} {t : Wide.Ticket} {c : Credit}
def hot : Credit → Bool
  | center _ => true
  | _ => false

def fee : Credit → Bool → ℚ
  | fresh,_ => 2^46
  | center M,_ => M
  | gone d M,b => if b then again d M else M
  | pin s t M,b => markedFee s t M b

def holds (w : Contacts.Path) (d : ℕ) (S : Finset Seed) : Credit → Prop
  | fresh => True
  | center M => Sparse play blank S d M ∧ ∀ x∈S,(play x).site d=w.site d
  | gone i M => i≤d ∧ Depart w S i M
  | pin s t M => 26 ≤ s ∧ s+4≤d ∧ Club play w S (s+t.d.val) t.j M ∧ ∀ x∈S,t.keeps s (play x) w

theorem shrink (h : holds w d S c) (p : D⊆S) : holds w d D c := by
  cases c with
  | fresh => trivial
  | center m => exact ⟨sparseMono play h.1 p le_rfl,fun x j => h.2 x (p j)⟩
  | gone i m =>
    exact ⟨h.1,h.2.age,sparseMono play h.2.sparse p le_rfl,
      fun x a y b => h.2.same _ (p a) _ (p b),fun x a => h.2.away _ (p a)⟩
  | pin s t m => exact ⟨h.1,h.2.1,h.2.2.1.restrict p,fun x a => h.2.2.2 _ (p a)⟩

theorem unused (h : holds w d S c) (unpaid : c=.fresh → (S.card:ℚ)≤2^46) :
    (S.card:ℚ) ≤ c.fee false := by
  cases c with
  | fresh => exact unpaid rfl
  | center m => exact sparseCount h.1
  | gone i m => exact sparseCount h.2.sparse
  | pin s t m => exact h.2.2.1.total (D:=options 8 t.j t.n) h.2.2.2

theorem low (h : holds w d S c) (b : Bool) : 0 ≤ c.fee b := by
  cases c with
  | fresh => unfold fee;positivity
  | center m => exact sparseNonneg play h.1
  | gone i m => cases b;exact sparseNonneg play h.2.sparse;exact h.2.cost
  | pin s t m =>
    cases b
    · exact mul_nonneg (Nat.cast_nonneg _) h.2.2.1.low
    exact Single.costNN (n:=t.n) ⟨h.2.2.1,h.2.2.2⟩

theorem deliver (h : holds w 36 S c) (g : Status) (plain : g=.pending ∨ g=.centered)
    (start : ∀ x∈S,(play x).site 36=w.site 36 ↔ g.live=true)
    (key : g.live=c.hot) :
    ∃ W, Flex.Input play w S g W ∧ W (!g.live) ≤ c.fee true := by
  cases c with
  | fresh =>
    rcases plain with rfl|rfl
    · exact ⟨_,uniformInput (Or.inl rfl) start,le_rfl⟩
    contradiction
  | center m =>
    rcases plain with rfl|rfl
    · contradiction
    exact ⟨_,centerOffer h.1 h.2,le_rfl⟩
  | gone i m =>
    rcases plain with rfl|rfl
    · exact ⟨_,h.2.input (fun x j e => Bool.false_ne_true ((start x j).mp e)),le_rfl⟩
    contradiction
  | pin s t m =>
    rcases plain with rfl|rfl
    · exact ⟨_,markOffer h.1 h.2.2.1 h.2.2.2,le_rfl⟩
    contradiction
#print axioms deliver
end Credit
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

