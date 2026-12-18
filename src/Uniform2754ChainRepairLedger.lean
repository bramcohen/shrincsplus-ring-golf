import Uniform2754ChainRepairLift
import Uniform2754ChainRepairPool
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
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Coins
variable {A : Finset (Fin n)} {r : Fin n → Run} {i : Fin n} {S : Fin n → Finset Seed}
    {Y : Wide.Repair.Offer (Fin n)} {v : DrawRanks n} {q z : ℕ}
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

