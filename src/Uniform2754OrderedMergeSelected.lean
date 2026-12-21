import Uniform2754OrderedNarrowComplete
import Uniform2754OrderedPeak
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


namespace Offers


def realized (B g : ℕ) (bs : List ℕ) (S : Fin n → Finset Seed)
    (T K : Finset (Fin n)) (v : DrawRanks n) (t : Tape) (u : Archive n) :=
  avg (fun A => renewCount B (narrow (goal B t) g bs K S u) T K (switchRanks T v A) t)

theorem realizedNN : 0 ≤ realized B g bs S T K v t u := by
  unfold realized renewCount avg
  refine div_nonneg (sum_nonneg fun A _ => ?_) (Nat.cast_nonneg _)
  refine div_nonneg (sum_nonneg fun b _ => ?_) (Nat.cast_nonneg _)
  refine sum_nonneg fun x _ => ?_
  unfold Contacts.Masks.ind
  split <;> norm_num

theorem mergeSelected (h : B≤44) (dates : calendar s bs)
    (hq : n≤q) (vr : Wave.valid q f) (ok : ∀ i,stable (S i))
    (H : Fin n → Bool) (C : Tape → Fin n → Account)
    (hot : ∀ t i,(C t i).hot=H i)
    (g : ℕ) (M : Policies) :
    ∃ (V : Finset (Archive n)) (v : Archive n → DrawRanks n) (t : Archive n → Tape),
      (∀ u∈V,permittedForm bs g q f M T K H u ∧
        witness B (t u) s g q f M T K (symbols (v u)) S (C (t u)) bs u) ∧
      wholeMean S (fun z => Contacts.Masks.ind (qualifies s B q f bs T K H z.1 z.2.1 z.2.2)) ≤
        ∑ u∈V,(u.rate bs * realized B g bs S T K (v u) (t u) u) * markedRate bs u := by
  obtain ⟨U,pass,bound⟩ := narrowComplete (T:=T) (K:=K) h dates hq vr ok H C hot g M
  obtain ⟨V,cover⟩ := joinFinite U
  obtain ⟨v,t,top⟩ := maximize U V (realized B g bs S T K) cover
  have perm {v t u} (hu : u∈U v t) : u.permitted bs g q f M T K (symbols v) B t := by
    obtain ⟨b,x,_,sel,_⟩ := (pass v t u hu).1
    exact ⟨b,x,sel⟩
  have forms (u) (m : u∈V) : permittedForm bs g q f M T K H u := by
    have hu := (top u m).1
    exact ⟨⟨v u,erase (perm hu)⟩,(pass _ _ _ hu).2⟩
  refine ⟨V,v,t,fun u m => ⟨forms u m,(pass _ _ _ (top u m).1).1⟩,bound.trans ?_⟩
  refine scoredMax dates U V (fun v t u => u.rate bs * realized B g bs S T K v t u)
    (fun u => u.rate bs * realized B g bs S T K (v u) (t u) u)
    (fun v t u hu => (cover u).mpr ⟨v,t,hu⟩)
    (fun u hu => mul_nonneg (forms u hu).2.1 realizedNN) ?_ ?_ ?_
  · intro a b u hu
    exact mul_le_mul_of_nonneg_left
      ((top u ((cover u).mpr ⟨a,b,hu⟩)).2 a b hu) (pass a b u hu).2.1
  · intro u hu d hd
    obtain ⟨v,k⟩ := (forms u hu).1
    rw [k.1,fullMask,if_neg hd]
  exact fun _ _ _ hu => (erase (perm hu)).1
#print axioms mergeSelected
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
