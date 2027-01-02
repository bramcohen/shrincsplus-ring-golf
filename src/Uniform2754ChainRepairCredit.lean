import Uniform2754ChainRepairCensus
import Uniform2754ChainRepairUniform
import Uniform2754ChainRepairSingle
import Uniform2754ChainRepairReleased
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
noncomputable section
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Coins
open Paired
variable {I : Type} [Fintype I] [DecidableEq I]
theorem partitionPrice (g : I → Status) (W : I → Bool → ℚ) :
    ((∏ j∈Flex.centers g,W j false) * (∏ j∈Flex.others g,W j true)) =
    ∏ j,W j (!(g j).live) := by
  unfold Flex.centers Flex.others
  rw [←prod_filter_mul_prod_filter_not (s:=univ) (p:=fun j => (g j).live=true)
    (f:=fun j => W j (!(g j).live))]
  congr 1
  · exact prod_congr rfl fun j a => by rw [(mem_filter.mp a).2];rfl
  exact prod_congr rfl fun j a => by rw [Bool.eq_false_iff.mpr (mem_filter.mp a).2];rfl

theorem outsideFactor (T : Finset I) (f : I → ℚ) :
    (∏ j : ↥(Tᶜ),f j.val) * (∏ j : ↥T,f j.val) = ∏ j,f j := by
  change (∏ j∈(Tᶜ).attach,f j.val) * (∏ j∈T.attach,f j.val) = _
  rw [prod_attach (Tᶜ) f,prod_attach T f]
  exact prod_compl_mul_prod _ _

theorem supportSize {T K : Finset (Fin n)} (k : K⊆T) :
    (Flex.centers (orient T K)).card=K.card ∧
    (Flex.others (orient T K)).card=T.card-K.card := by
  have eq : (Flex.centers (orient T K)).card=K.card := by
    refine card_bij (fun j _ => j.val) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
    · intro i h
      by_contra missing
      have a := (mem_filter.mp h).2
      simp [orient,missing,Status.live] at a
    intro i h
    exact ⟨⟨i,k h⟩,mem_filter.mpr ⟨mem_univ _,by simp [orient,h,Status.live]⟩,rfl⟩
  have total : (Flex.centers (orient T K)).card+(Flex.others (orient T K)).card=T.card := by
    rw [Flex.centers,Flex.others,card_filter_add_card_filter_not,card_univ,Fintype.card_coe]
  exact ⟨eq,by omega⟩
end Coins
end
noncomputable section
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Coins
open Paired
variable {K T : Finset (Fin n)} {v : DrawRanks n} {S : Fin n → Finset Seed} {t : Tape}
theorem paidUsing (h : B≤44) (k : K⊆T) (F : Fin n → ℚ)
    (low : ∀ i,0 ≤ F i) (off : ∀ i∉T,((S i).card:ℚ)≤F i) {a : ℚ}
    (m : table8 K.card (T.card-K.card) ≤ a) (pos : 0≤a)
    (u : ∀ i : ↥T,∃ W : Bool → ℚ,
      Flex.Input play (goal B t) (selectedSeeds (goal B t) S T K i) (orient T K i) W ∧
      W (!(orient T K i).live)≤F i.val) :
    avg (fun R => renewCount B S T K (switchRanks T v R) t) ≤ (∏ j,F j)*a := by
  choose W input cap using u
  refine (forcedMean (v:=v) h input).trans ?_
  obtain ⟨e,g⟩ := supportSize k
  rw [singlePay,partitionPrice,e,g,←mul_assoc,Nat.cast_prod]
  have n0 : 0 ≤ (∏ i : ↥(Tᶜ), ((S i.val).card:ℚ)) := prod_nonneg fun i _ => Nat.cast_nonneg _
  have n1 : 0 ≤ ∏ j,W j (!(orient T K j).live) := prod_nonneg fun i _ => (input i).low _
  refine le_trans (mul_le_mul_of_nonneg_left m (mul_nonneg n0 n1)) ?_
  apply mul_le_mul_of_nonneg_right _ pos
  rw [←outsideFactor T F]
  exact mul_le_mul (prod_le_prod (fun _ _ => Nat.cast_nonneg _) (fun i _ =>
    off i.val (mem_compl.mp i.property))) (prod_le_prod (fun i _ => (input i).low _)
    (fun i _ => cap i)) n1 (prod_nonneg fun i _ => low i.val)
end Coins
end
noncomputable section
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Coins
open PhysicalRanks Paired
variable {D : Finset Seed} {M : ℚ} {r : Run}
theorem centerOffer (u : Sparse play blank D 36 M) (entry : ∀ x∈D,(play x).site 36=w.site 36) :
    Flex.Input play w D .centered (fun e => if e then 2^46 else M) := by
  have lo := sparseNonneg play u
  have easy := uniformInput (D:=D) (w:=w) (g:=.centered) (Or.inr rfl)
    (fun x j => iff_of_true (entry x j) rfl)
  refine ⟨Or.inr rfl,?_,easy.start,?_,easy.guard,easy.marks⟩
  · intro b;cases b <;> simp [lo]
  intro r v c
  by_cases e : r.toll=1
  · simpa only [e,decide_true,if_true,crude,true_or] using easy.runs r v c
  have nz : r≠.dark := by rintro rfl;contradiction
  have f : r.first8=0 := by cases r <;> simp [Run.toll,Run.first8] at e nz ⊢
  have p : Sparse play blank D (36+r.first8) M := by rwa [f,Nat.add_zero]
  simp only [e,decide_false,Bool.false_eq_true,if_false,bits8,div_mul_eq_mul_div,one_mul]
  exact longPrice v nz p (filter_subset _ _) (w:=w) (fun _ m => (mem_filter.mp m).2)

def markedFee (s : ℕ) (t : Wide.Ticket) (M : ℚ) (b : Bool) : ℚ :=
  if b then M*tenth (s+t.d.val) t.j t.n else (options 8 t.j t.n).card*M

theorem markOffer {t : Wide.Ticket} (l : 26 ≤ s) 
    (u : Club play w D (s+t.d.val) t.j M)
    (e : ∀ x∈D,t.keeps s (play x) w) :
    Flex.Input play w D .pending (markedFee s t M) :=
  Single.input (n:=t.n) ⟨u,e⟩ (by omega)

theorem markAgain {x y : Wide.Ticket} {S : Finset Seed}
    (u : Club play w D (28+x.d.val) x.j M) (kept : ∀ a∈D,x.keeps 28 (play a) w) (sub : S⊆D)
    (e : ∀ a∈S,y.keeps 32 (play a) w) :
    Club play w S (32+y.d.val) y.j (markedFee 28 x M true) :=
  Single.cross (n:=x.n) ⟨u,kept⟩ (k:=32+y.d.val) (q:=y.n) (by omega) (by omega) y.small sub e
end Coins
end
noncomputable section
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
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
end Credit
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
