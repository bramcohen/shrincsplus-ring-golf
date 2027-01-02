import Uniform2754ChainRepairMove
import Uniform2754ChainRepairRoster
import Uniform2754ChainRepairPopulation
import Uniform2754ChainRepairClear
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
section
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Coins
theorem fixedOnly {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] {P : Prop} [Decidable P]
    (f : B → A) (h : ¬P) :
    (if P then univ else univ.filter fun x : A × B => x.1=f x.2).card ≤ Fintype.card B := by
  rw [if_neg h,←card_univ]
  refine card_le_card_of_injOn Prod.snd (fun _ _ => mem_univ _) ?_
  intro x hx y hy e
  exact Prod.ext ((mem_filter.mp hx).2.trans ((congrArg f e).trans (mem_filter.mp hy).2.symm)) e

theorem offPool {U : Finset (Fin n)} {i : Fin n} (l : i∉U) {S : Finset Seed} (sub : S⊆pool B U i) :
    (S.card:ℚ)≤2^46 := by
  have e : (pool B U i).card ≤ Fintype.card Tape :=
    fixedOnly (fun t => backward t B (siteAt 0)) l
  have b : Fintype.card Tape=2^46 := by simp only [Tape,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
  exact_mod_cast (card_le_card sub).trans (e.trans b.le)
#print axioms offPool
end Coins
end

variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Coins
variable {A : Finset (Fin n)} {r : Fin n → Run} {i : Fin n} {S : Fin n → Finset Seed}
section
variable {Y : Wide.Repair.Offer (Fin n)} {v : DrawRanks n} {q z : ℕ}

def billStep (s : ℕ) (c : Fin n → Credit) (r : Fin n → Run) (Y : Wide.Repair.Offer (Fin n)) :=
  fun i => Credit.move s (c i) (r i) (booked Y i)
def blankBill (n : ℕ) := fun _ : Fin n => Credit.fresh

theorem initialStep (m : r∈traces A) (l : s=28 ∨ s=32) :
    ∀ i,Credit.holds w (s+4) (sieve S (gate w s A Y r) i) (billStep s (blankBill n) r Y i) := by
  intro i
  obtain ⟨u,e⟩ := traced (i:=i) m
  unfold billStep Credit.move
  split
  · rename_i a
    exact Credit.fromFree u a (by omega) (fun _ h => (mem_filter.mp h).2.1 (e.mp a))
  split
  · trivial
  rename_i t b
  exact Credit.asPin (c:=.fresh) trivial (by omega) (by omega) rfl t
    (fun _ h => (mem_filter.mp h).2.2 _ (bookedSome b))

theorem lastStep {c : Fin n → Credit}
    (h : ∀ i,Credit.holds w 32 (S i) (c i)) (b : ∀ i,(c i).recent)
    (k : ∀ i,(c i).hot=((r i).atSlot 0).central) (m : r∈traces A) :
    ∀ i,Credit.holds w 36 (sieve S (gate w 32 A Y r) i) (billStep 32 c r Y i) := by
  intro i
  obtain ⟨u,e⟩ := traced (i:=i) m
  have a := Credit.shrink (h i) (show sieve S (gate w 32 A Y r) i ⊆ S i from filter_subset _ _)
  unfold billStep Credit.move
  split
  · rename_i l
    exact Credit.directNext a (b i) (k i) l u (fun _ h => (mem_filter.mp h).2.1 (e.mp l))
  rename_i off
  have g : (c i).hot=false := by rw [k,not_not.mp off];rfl
  split
  · exact Credit.heldLater a g
  rename_i t b
  exact Credit.asPin a (by decide) (by decide) g t
    (fun _ h => (mem_filter.mp h).2.2 _ (bookedSome b))

theorem billFresh {c : Fin n → Credit} (m : r∈traces A)
    (u : billStep s c r Y i=.fresh) : c i=.fresh ∧ i∉A ∪ marksOf Y := by
  unfold billStep Credit.move Credit.done at u
  split at u
  · split at u <;> contradiction
  rename_i h
  split at u
  · rename_i v
    exact ⟨u,fun j => (mem_union.mp j).elim (fun a => h ((traced m).2.mpr a)) (bookedNone v)⟩
  contradiction
#print axioms initialStep
#print axioms lastStep
end

variable {Y : Wide.Repair.Offer (Fin n)} {v : DrawRanks n} {q z : ℕ}
    {T U : Finset (Fin n)} {c : Roles n} {E : ℕ → ℕ → ℚ} {t : Tape}

def finalRate (B : ℕ) (T : Finset (Fin n)) (v : DrawRanks n) (t : Tape)
    (S : Fin n → Finset Seed) (K : Finset (Fin n)) :=
  avg (fun R => renewCount B S T K (switchRanks T v R) t)

def correct (n : ℕ) (E : ℕ → ℕ → ℚ) :=
  ∀ a b,a+b≤n → table8 a b≤E a b ∧ 0≤E a b

theorem charge (h : B≤44) (k : correct n E)
    {a : Fin n → Credit} (hot : ∀ i,i∈final r ↔ (a i).hot=true)
    (d : ∀ i,Credit.holds (goal B t) 36 (S i) (a i))
    (l : ∀ i∉T,a i=.fresh → (S i).card ≤ (pool B U i).card ∧ i∉U) :
    finalRate B T v t S (final r) ≤ endPayment T (final r) a E := by
  have sub : (final r).card≤n := by simpa using card_le_univ (final r)
  have small : T.card≤n := by simpa using card_le_univ T
  have rate := k (final r).card (T.card-(final r).card) (by omega)
  refine clear h rate.1 rate.2 d hot ?_
  intro i j g
  exact (Nat.cast_le.mpr (l i j g).1).trans (offPool (B:=B) (l i j g).2 (Subset.refl _))

theorem initialHot (i : Fin n) :
    (billStep s (blankBill n) r Y i).hot=((r i).atSlot 3).live :=
  Credit.moveHot (fun _ => rfl) _ _

theorem onePrice (h : B≤44) (k : correct n E) (a : c.support=U)
    (m : c.A=∅ ∧ c.ys.1=[]) (f : r∈traces c.D) :
    finalRate B c.T v t (sieve (pool B U) (gate (goal B t) 32 c.D c.ys.2 r)) (final r) ≤
    endPayment c.T (final r) (billStep 32 (blankBill n) r c.ys.2) E := by
  refine charge (U:=U) h k (fun i => by rw [initialHot,finalTrue]) (initialStep f (Or.inr rfl)) ?_
  intro i hi u
  refine ⟨card_le_card (filter_subset _ _),?_⟩
  have z := (billFresh f u).2
  rw [←a,Roles.support,m.1,m.2]
  simp [marksOf] at z ⊢
  tauto

theorem twoPrice {p : Fin n → Run} (h : B≤44) (k : correct n E) (a : c.support=U)
    (f : p∈traces c.A) (g : r∈traces c.D) (j : final p=first r) :
    let w := goal B t
    let D := sieve (pool B U) (gate w 28 c.A c.ys.1 p)
    let I := billStep 28 (blankBill n) p c.ys.1
    finalRate B c.T v t (sieve D (gate w 32 c.D c.ys.2 r)) (final r) ≤
      endPayment c.T (final r) (billStep 32 I r c.ys.2) E := by
  intro w D I
  have e (i : Fin n) : (I i).hot=((r i).atSlot 0).central :=
    Bool.eq_iff_iff.mpr (by unfold I; rw [initialHot,←finalTrue,j,firstTrue])
  have l (i : Fin n) : r i=.dark → (I i).hot=false := fun u => by rw [e,u];rfl
  refine charge (U:=U) h k ?_ (lastStep (initialStep f (Or.inl rfl))
      (fun _ => Credit.moveRecent _ _) e g) ?_
  · intro i;unfold billStep;rw [Credit.moveHot (l i),finalTrue]
  intro i hi u
  obtain ⟨y,z⟩ := billFresh g u
  have b := (billFresh f y).2
  refine ⟨card_le_card ((filter_subset _ _).trans (filter_subset _ _)),?_⟩
  rw [←a,Roles.support,mem_union,mem_union]
  tauto
#print axioms twoPrice
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
