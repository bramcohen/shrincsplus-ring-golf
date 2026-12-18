import Uniform2754ChainRepairPhysicalTight
import Uniform2754ChainRepairPhysicalAverage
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

namespace Coins.Account
open PhysicalRanks Paired Wide.Repair.Hybrid Paths
variable {bs : List ℕ} {us : Atlas (Fin n)} {m m' : Masks} {g : ℕ} {X Y : Tracks n}
    {z : Lanes n} {K T : Finset (Fin n)} {v : DrawRanks n} {S : Fin n → Finset Seed}
    {t : Tape} {c : Fin n → Account} {a : Fin n → Contacts.Path} {q f : ℕ}
    {R : Ranks (Fin n)} {p : Choose (Fin n)} {M : Policies} {u : Archive n}
    {x : Fin n → Seed} {b : Bonus n}

def permittedForm (bs : List ℕ) (g q f : ℕ) (M : Policies) (T K : Finset (Fin n))
    (H : Fin n → Bool) (u : Archive n) : Prop :=
  (∃ v,u.form bs g q f M (terminalLane T K) v) ∧ 0≤u.rate bs ∧
    compatible g u.masks u.tracks (terminalLane T K) bs u.rows ∧
    (∀ i,u.initial g bs T K i=.centered ↔ H i=true)

theorem joinFinite {I J A : Type} [Fintype I] [Fintype J] [DecidableEq A]
    (U : I → J → Finset A) :
    ∃ V : Finset A, ∀ x,x∈V ↔ ∃ i j,x∈U i j := by
  refine ⟨univ.biUnion fun i => univ.biUnion (U i),?_⟩
  simp only [mem_biUnion,mem_univ,true_and,implies_true]

theorem mergeRanks {E : ℕ → ℕ → ℚ} (h : B≤44) (dates : calendar s bs)
    (hq : n≤q) (vr : Wave.valid q f)
    (tbl : table8 K.card (T.card-K.card) ≤ E K.card (T.card-K.card))
    (pos : 0≤E K.card (T.card-K.card)) (ok : ∀ i,stable (S i))
    (H : Fin n → Bool) (C : Tape → Fin n → Account)
    (initial : ∀ t i,ready (goal B t) s (S i) (C t i))
    (hot : ∀ t i,(C t i).hot=H i)
    (g : ℕ) (M : Policies) :
    ∃ V : Finset (Archive n),
      (∀ u∈V,permittedForm bs g q f M T K H u) ∧
      wholeMean S (fun z => Contacts.Masks.ind (qualifies s B q f bs T K H z.1 z.2.1 z.2.2)) ≤
        avg (fun t => ∑ u∈V,(u.rate bs * u.price S (C t) s g bs T K E) * markedRate bs u) := by
  obtain ⟨U,pass,bound⟩ := tightComplete h dates hq vr tbl pos ok H C initial hot g M
  obtain ⟨V,cover⟩ := joinFinite U
  have forms (u) (m : u∈V) : permittedForm bs g q f M T K H u := by
    obtain ⟨v,t,k⟩ := (cover u).mp m
    exact ⟨⟨v,erase (pass v t u k).1⟩,(pass v t u k).2⟩
  refine ⟨V,forms,bound.trans ?_⟩
  rw [avgSwap]
  apply avgMono
  intro t
  have low : s ≤ 36 := by cases bs <;> simp only [calendar] at dates <;> omega
  refine scored dates (fun v => U v t) V
    (fun u => u.rate bs * u.price S (C t) s g bs T K E) ?_ ?_ ?_ ?_
  · exact fun v u hu => (cover u).mpr ⟨v,t,hu⟩
  · intro u hu
    exact mul_nonneg (forms u hu).2.1 (ratePositive pos
      (fun i => validSound (initial t i _ (Subset.refl _)) low))
  · intro u hu d hd
    obtain ⟨v,k⟩ := (forms u hu).1
    rw [k.1,fullMask,if_neg hd]
  exact fun v u hu => (erase (pass v t u hu).1).1

#print axioms mergeRanks
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

