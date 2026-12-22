import Uniform2754CompleteEvaluate
import Uniform2754HighLoadCarrierTapeChain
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

/-! Carry a separate first-activation density through the tape-indexed
rolling bound. This follows the archive and team sums in CarrierTapeChain.
Only the initial charge changes. -/

namespace Coins.Account
open PhysicalRanks Paired Wide.Repair.Hybrid Paths
variable {bs : List ℕ} {us : Atlas (Fin n)} {m m' : Masks} {g : ℕ} {X Y : Tracks n}
    {z : Lanes n} {K T : Finset (Fin n)} {v : DrawRanks n} {S : Tape → Fin n → Finset Seed}
    {t : Tape} {c : Fin n → Account} {a : Fin n → Contacts.Path} {q f : ℕ}
    {R : Ranks (Fin n)} {p : Choose (Fin n)} {M : Policies} {u : Archive n}
    {x : Fin n → Seed} {b : Bonus n}

variable {Dens : Tape → Fin n → ℚ}

theorem densityTight {E : ℕ → ℕ → ℚ} (h : B≤44) (dates : calendar s bs)
    (hq : n≤q) (vr : Wave.valid q f)
    (tbl : table8 K.card (T.card-K.card) ≤ E K.card (T.card-K.card))
    (pos : 0≤E K.card (T.card-K.card)) (ok : ∀ t i,stable (S t i))
    (inv : ∀ (b : Bonus n) t,S (Coins.shift b t)=S t)
    (H : Fin n → Bool) (C : Tape → Fin n → Account)
    (initial : ∀ t i,ready (goal B t) s (S t i) (C t i))
    (hot : ∀ t i,(C t i).hot=H i) (lim : ∀ t, Limits s (S t) (C t) (Dens t))
    (g : ℕ) (M : Policies) :
    ∃ U : DrawRanks n → Tape → Finset (Archive n),
      (∀ v t,∀ u∈U v t,u.permitted bs g q f M T K (symbols v) B t ∧ 0≤u.rate bs ∧
        compatible g u.masks u.tracks (terminalLane T K) bs u.rows ∧
        (∀ i,u.initial g bs T K i=.centered ↔ H i=true)) ∧
      wholeMean' S (fun z => Contacts.Masks.ind (qualifies s B q f bs T K H z.1 z.2.1 z.2.2)) ≤
        avg (fun v => avg (fun t => ∑ u∈U v t,u.rate bs * reduced (Dens t) (S t) (C t) s g bs T K E u)) := by
  have offer (v : DrawRanks n) (t : Tape) (A : Ranks ↥T) (b : Bonus n) (x : Fin n → Seed)
      (_ : x∈Fintype.piFinset (S t)) (p : requests s B q f bs T K H v t A b x) :
      offered bs q f (symbols v) (play ∘ shifts b x) (goal B (Coins.shift b t)) ∧
      (∀ i,(C t i).hot=live (play (shifts b x i)) (goal B (Coins.shift b t)) s) ∧
      (∀ i,i∈K ↔ live (play (shifts b x i)) (goal B (Coins.shift b t)) 36=true) ∧
      terminalTrial B T K (switchRanks T v A) t b.1 x b.2 := by
    obtain ⟨cover,start,key,term⟩ := p
    refine ⟨?_,fun i => (hot t i).trans (start i),key,term⟩
    intro d hd j
    have stop := tiny dates d hd
    exact (cover d hd j).imp_right (preserved A b (by omega)).mp
  choose U pass bound using fun v t => densityAnchor (lim t) h dates hq vr tbl pos (initial t)
    (requests s B q f bs T K H v t) (offer v t) g M
  refine ⟨U,?_,?_⟩
  · intro v t u m
    simpa only [hot] using pass v t u m
  rw [refreshed' S ok inv (qualifies s B q f bs T K H) T]
  exact avgMono fun v => avgMono fun t => bound v t

theorem densityMerge {E : ℕ → ℕ → ℚ} (h : B≤44) (dates : calendar s bs)
    (hq : n≤q) (vr : Wave.valid q f)
    (tbl : table8 K.card (T.card-K.card) ≤ E K.card (T.card-K.card))
    (pos : 0≤E K.card (T.card-K.card)) (ok : ∀ t i,stable (S t i))
    (inv : ∀ (b : Bonus n) t,S (Coins.shift b t)=S t)
    (H : Fin n → Bool) (C : Tape → Fin n → Account)
    (initial : ∀ t i,ready (goal B t) s (S t i) (C t i))
    (hot : ∀ t i,(C t i).hot=H i) (lim : ∀ t, Limits s (S t) (C t) (Dens t))
    (g : ℕ) (M : Policies) :
    ∃ V : Finset (Archive n),
      (∀ u∈V,permittedForm bs g q f M T K H u) ∧
      wholeMean' S (fun z => Contacts.Masks.ind (qualifies s B q f bs T K H z.1 z.2.1 z.2.2)) ≤
        avg (fun t => ∑ u∈V,(u.rate bs * reduced (Dens t) (S t) (C t) s g bs T K E u) * markedRate bs u) := by
  obtain ⟨U,pass,bound⟩ := densityTight h dates hq vr tbl pos ok inv H C initial hot lim g M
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
    (fun u => u.rate bs * reduced (Dens t) (S t) (C t) s g bs T K E u) ?_ ?_ ?_ ?_
  · exact fun v u hu => (cover u).mpr ⟨v,t,hu⟩
  · intro u hu
    exact mul_nonneg (forms u hu).2.1 (reducedNN (lim t).nn pos
      (fun i => validSound (initial t i _ (Subset.refl _)) low))
  · intro u hu d hd
    obtain ⟨v,k⟩ := (forms u hu).1
    rw [k.1,fullMask,if_neg hd]
  exact fun v u hu => (erase (pass v t u hu).1).1

theorem densityTeams {E : ℕ → ℕ → ℚ} (h : B≤44) (dates : calendar s bs)
    (hq : n≤q) (vr : Wave.valid q f) (D : Finset (Teams n))
    (tbl : ∀ i : Teams n,table8 i.live.card (i.all.card-i.live.card) ≤ i.cost E)
    (pos : ∀ i : Teams n,0 ≤ i.cost E) (ok : ∀ t i,stable (S t i))
    (inv : ∀ (b : Bonus n) t,S (Coins.shift b t)=S t)
    (H : Fin n → Bool) (C : Tape → Fin n → Account)
    (initial : ∀ t i,ready (goal B t) s (S t i) (C t i))
    (hot : ∀ t i,(C t i).hot=H i) (lim : ∀ t, Limits s (S t) (C t) (Dens t))
    (g : ℕ) (M : Policies) :
    ∃ V : Finset (Tagged n),
      (∀ j∈V,admittedForm bs g q f M H j) ∧
      wholeMean' S (fun z => Contacts.Masks.ind (allEvent D s B q f bs H z)) ≤
        avg (fun t => ∑ u∈V,(u.2.rate bs * reduced (Dens t) (S t) (C t) s g bs u.1.all u.1.live E u.2) *
          markedRate bs u.2) := by
  choose U pass le using fun i : Teams n => densityMerge (K:=i.live) (T:=i.all)
    h dates hq vr (E:=E) (tbl i) (pos i) ok inv H C initial hot lim g M
  refine ⟨D.sigma U,?_,?_⟩
  · rintro ⟨i,u⟩ hu
    exact pass i u (mem_sigma.mp hu).2
  refine le_trans (allTeams' D S (fun i z => qualifies s B q f bs i.all i.live H z.1 z.2.1 z.2.2)) ?_
  refine (sum_le_sum fun i _ => le i).trans ?_
  rw [←meanSpl]
  apply avgMono;intro t
  rw [sum_sigma]

theorem densityRollup {E : ℕ → ℕ → ℚ} {F : ℕ → Lanes n → ℚ}
    (h : B≤44) (dates : calendar s bs)
    (hq : n≤q) (vr : Wave.valid q f) (D : Finset (Teams n))
    (tbl : ∀ i : Teams n,table8 i.live.card (i.all.card-i.live.card) ≤ i.cost E)
    (pos : ∀ i : Teams n,0 ≤ i.cost E) (ok : ∀ t i,stable (S t i))
    (inv : ∀ (b : Bonus n) t,S (Coins.shift b t)=S t)
    (H : Fin n → Bool) (C : Tape → Fin n → Account)
    (initial : ∀ t i,ready (goal B t) s (S t i) (C t i))
    (hot : ∀ t i,(C t i).hot=H i) (lim : ∀ t, Limits s (S t) (C t) (Dens t))
    (g : ℕ) (M : Policies)
    (low : ∀ z,0 ≤ F 36 z) (atEnd : ∀ t : Teams n,t.cost E ≤ F 36 t.final)
    (localFees : recurring g q f M F bs)
    (A : Finset (Lanes n)) (start : ∀ a : Lanes n,(∀ i,a i=.centered ↔ H i=true) → a∈A) :
    wholeMean' S (fun z => Contacts.Masks.ind (allEvent D s B q f bs H z)) ≤
      avg (fun t => ∑ a∈A,startFee (Dens t) (S t) (C t) s a * F s a) := by
  obtain ⟨V,legal,bound⟩ := densityTeams h dates hq vr D tbl pos ok inv H C initial hot lim g M
  have early : s≤36 := by cases bs <;> simp only [calendar] at dates <;> omega
  exact bound.trans (avgMono fun t =>
    evaluateReduced (lim t).nn dates (fun i => validSound (initial t i _ (Subset.refl _)) early)
      low atEnd localFees A start V legal)

open Rolling Colors
theorem densityRolling {E : ℕ → ℕ → ℚ} {T : ℕ → Table} {L : ℕ → Rolling.Step}
    (h : B≤44) (dates : calendar s bs)
    (hq : n≤q) (vr : Wave.valid q f) (D : Finset (Teams n))
    (tbl : ∀ i : Teams n,table8 i.live.card (i.all.card-i.live.card) ≤ i.cost E)
    (pos : ∀ i : Teams n,0 ≤ i.cost E) (ok : ∀ t i,stable (S t i))
    (inv : ∀ (b : Bonus n) t,S (Coins.shift b t)=S t)
    (H : Fin n → Bool) (C : Tape → Fin n → Account)
    (initial : ∀ t i,ready (goal B t) s (S t i) (C t i))
    (hot : ∀ t i,(C t i).hot=H i) (lim : ∀ t, Limits s (S t) (C t) (Dens t))
    (g : ℕ) (M : Policies)
    (nn : ∀ d,good (T d)) (atEnd : ∀ t : Teams n,t.cost E ≤ rescale T 36 t.final)
    (accept : ∀ d∈bs,Colors.accepts (n:=n) g q f d M (L d))
    (step : ∀ d∈bs,∀ a,Rolling.roll (L d) (T (d+4)) a ≤ T d a)
    (A : Finset (Lanes n)) (start : ∀ a : Lanes n,(∀ i,a i=.centered ↔ H i=true) → a∈A) :
    wholeMean' S (fun z => Contacts.Masks.ind (allEvent D s B q f bs H z)) ≤
      avg (fun t => ∑ a∈A,startFee (Dens t) (S t) (C t) s a * rescale T s a) := by
  exact densityRollup h dates hq vr D tbl pos ok inv H C initial hot lim g M
    (fun _ => mul_nonneg (Nat.cast_nonneg _) (nn _ _)) atEnd (byStep dates nn accept step) A start

#print axioms densityTight
#print axioms densityMerge
#print axioms densityTeams
#print axioms densityRollup
#print axioms densityRolling
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
