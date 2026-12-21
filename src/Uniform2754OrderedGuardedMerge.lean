import Uniform2754OrderedGuardedComplete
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

variable {τ : Tape}

theorem guardedMerge (h : B≤44) (dates : calendar s bs)
    (hq : n≤q) (vr : Wave.valid q f) (ok : ∀ i,stable (S i))
    (H : Fin n → Bool) (C : Fin n → Account) (hot : ∀ i,(C i).hot=H i)
    (g : ℕ) (M : Policies) :
    ∃ (V : Finset (Archive n)) (v : Archive n → DrawRanks n),
      (∀ u∈V,permittedForm bs g q f M T K H u ∧
        witness B τ s g q f M T K (symbols (v u)) S C bs u) ∧
      guardedMean τ S (fun z => qualifies s B q f bs T K H z.1 z.2.1 z.2.2) ≤
        ∑ u∈V,(u.rate bs * realized B g bs S T K (v u) τ u) * markedRate bs u := by
  obtain ⟨U,pass,bound⟩ := guardedComplete (τ:=τ) (T:=T) (K:=K) h dates hq vr ok H C hot g M
  let U' := fun v (_ : Unit) => U v
  obtain ⟨V,cover⟩ := joinFinite U'
  obtain ⟨v,_,top⟩ := maximize U' V (fun v _ => realized B g bs S T K v τ) cover
  have perm {v u} (hu : u∈U v) : u.permitted bs g q f M T K (symbols v) B τ := by
    obtain ⟨b,x,_,sel,_⟩ := (pass v u hu).1
    exact ⟨b,x,sel⟩
  have forms (u) (m : u∈V) : permittedForm bs g q f M T K H u := by
    have hu : u∈U (v u) := (top u m).1
    exact ⟨⟨v u,erase (perm hu)⟩,(pass _ _ hu).2⟩
  refine ⟨V,v,fun u m => ⟨forms u m,(pass (v u) u (top u m).1).1⟩,bound.trans ?_⟩
  refine le_trans ?_ (scored dates U V (fun u => u.rate bs * realized B g bs S T K (v u) τ u)
    (fun a u hu => (cover u).mpr ⟨a,(),hu⟩)
    (fun u hu => mul_nonneg (forms u hu).2.1 realizedNN) ?_ (fun _ _ hu => (erase (perm hu)).1))
  · apply avgMono
    intro a
    refine sum_le_sum fun u hu => mul_le_mul_of_nonneg_left ?_ (pass a u hu).2.1
    exact (top u ((cover u).mpr ⟨a,(),hu⟩)).2 a () hu
  intro u hu d hd
  obtain ⟨v,k⟩ := (forms u hu).1
  rw [k.1,fullMask,if_neg hd]
#print axioms guardedMerge
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
