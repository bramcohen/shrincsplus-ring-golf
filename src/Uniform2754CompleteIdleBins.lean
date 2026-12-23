import Uniform2754CompleteFrontBins
/-! An idle lane has no later order in a compatible archive. Replacing
only these cold accounts by fresh accounts preserves the script. This
lets the density calculation charge the size of the actual seed set
for every unused lane, including unused marked helpers.

The rollup below follows Uniform2754CompleteDensityChain with the new
initial debit. The original account and suffix bounds are unchanged. -/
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

open Coins.Density
local instance : DecidableEq Coins.Account := Classical.typeDecidableEq _

namespace Idle

theorem retreat (a : Operation) (l : Lane) (b : Bool) (h : a.agrees l)
    (e : a.advances b l = .none) : a = .idle ∧ l = .none := by
  cases a <;> cases l <;> cases b <;> simp_all [Operation.agrees,Operation.advances,Operation.finishes]

theorem inactive {i : Fin n} {C D : Account}
    (valid : compatible g m X z bs us)
    (none : Account.backward g m X z bs us i = .none)
    (same : C.hot = D.hot) :
    script g i m (X i) C bs us = script g i m (X i) D bs us ∧
    (program s C (script g i m (X i) C bs us) → program s D (script g i m (X i) D bs us)) ∧
    (process s C (script g i m (X i) C bs us)).hot =
      (process s D (script g i m (X i) D bs us)).hot := by
  induction bs generalizing us s with
  | nil => simp [script,program,process,same]
  | cons b bs ih =>
    cases us with
    | nil => contradiction
    | cons y ys =>
      rw [compatible] at valid
      obtain ⟨op,v⟩ := retreat _ _ _ (valid.1 i) none
      have data : X i b = .dark ∧ readRow g b i (m b) y = [] := by
        unfold ops view at op
        split at op
        next h =>
          refine ⟨h,?_⟩
          cases k : readRow g b i (m b) y with
          | nil => rfl
          | cons u w => simp only [k] at op; split at op <;> contradiction
        split_ifs at op
      obtain ⟨a,p,h⟩ := ih (s:=s+4) valid.2 v
      simp only [script,choose,data.1,data.2,if_true,Act.target,program,Act.allowed,process]
      exact ⟨congrArg _ a,fun e => ⟨e.1,same.symm.trans e.2.1,p e.2.2⟩,h⟩

#print axioms inactive

def clear (c : Fin n → Account) (z : Lanes n) (i : Fin n) : Account :=
  if z i = .none then .ordinary .fresh else c i

def ceilingRate (d : Fin n → ℚ) (z : Lanes n) (i : Fin n) : ℚ :=
  if z i = .none then 1 else d i

theorem adapt (yes : u.admits B t s g c bs T K x) :
    let l := u.initial g bs T K
    u.orders g c bs = u.orders g (clear c l) bs ∧
    u.admits B t s g (clear c l) bs T K x := by
  let l := u.initial g bs T K
  have each (i : Fin n) :
      u.orders g c bs i = u.orders g (clear c l) bs i ∧
      program s (clear c l i) (u.orders g (clear c l) bs i) ∧
      (process s (clear c l i) (u.orders g (clear c l) bs i)).hot = live (play (x i)) (goal B t) 36 := by
    simp only [Archive.orders,acts,clear]
    split
    next h =>
      have cold : (c i).hot = (Account.ordinary .fresh).hot := by
        apply Bool.eq_false_iff.mpr
        intro e
        have a : l i = .centered := (anchor yes i).mpr e
        rw [h] at a
        contradiction
      obtain ⟨e,p,h'⟩ := inactive (s:=s) yes.2.2 h cold
      exact ⟨e,p (yes.1 i).1,h'.symm.trans (yes.1 i).2.2⟩
    exact ⟨rfl,(yes.1 i).1,(yes.1 i).2.2⟩
  refine ⟨funext fun i => (each i).1,?_,yes.2⟩
  intro i
  refine ⟨(each i).2.1,?_,(each i).2.2⟩
  rw [← (each i).1]
  exact (yes.1 i).2.1

theorem limits {d : Fin n → ℚ} (lim : Limits s S c d) (hs : s ≤ 46) (z : Lanes n) :
    Limits s S (clear c z) (ceilingRate d z) := by
  constructor
  · intro i
    rw [ceilingRate]
    split
    · exact zero_le_one
    exact lim.nn i
  intro i h
  by_cases e : z i = .none
  · intro y
    rw [ceilingRate,if_pos e,one_mul]
    have card : (Density.fiber (S i) y).card ≤ (Density.fiber univ y).card :=
      card_le_card (filter_subset_filter _ (subset_univ _))
    rw [fullFiber hs] at card
    exact_mod_cast card
  rw [clear,if_neg e] at h
  rw [ceilingRate,if_neg e]
  exact lim.bound i h

#print axioms adapt
#print axioms limits

/-- Charge the actual seed count each time the whole suffix leaves a
label unused. Used labels retain their original activation costs. -/
def debit (N : ℕ) (c : Account) (s : ℕ) (p : Lane) (d : ℚ) :=
  if p = .none then (N : ℚ) else Density.debit N c s p d

def total (N : Fin n → ℕ) (c : Fin n → Account) (s : ℕ) (d : Fin n → ℚ) (z : Lanes n) :=
  ∏ i, debit (N i) (c i) s (z i) (d i)

theorem totalEq (N : Fin n → ℕ) (d : Fin n → ℚ) (c : Fin n → Account) (s : ℕ) (z : Lanes n) :
    Density.total N (clear c z) s (ceilingRate d z) z = total N c s d z := by
  apply prod_congr rfl
  intro i _
  by_cases e : z i = .none
  · simp [clear,debit,Density.debit,e,reserve,settle]
  simp only [clear,ceilingRate,debit,if_neg e]

def charge (d : Fin n → ℚ) (S : Fin n → Finset Seed) (c : Fin n → Account) (s g : ℕ)
    (bs : List ℕ) (T K : Finset (Fin n)) (E : ℕ → ℕ → ℚ) (u : Archive n) :=
  if K⊆T then
    total (fun i => (S i).card) c s d (u.initial g bs T K) *
      (∏ i, traceRate g u.masks u.tracks (terminalLane T K) i bs u.rows) * E K.card (T.card-K.card)
  else 0

theorem admit {d : Fin n → ℚ} (lim : Limits s S c d) {E : ℕ → ℕ → ℚ}
    (h : B≤44) (dates : calendar s bs)
    (tbl : table8 K.card (T.card-K.card) ≤ E K.card (T.card-K.card))
    (pos : 0≤E K.card (T.card-K.card))
    (initial : ∀ i,ready (goal B t) s (S i) (c i))
    (yes : u.admits B t s g c bs T K x) :
    avg (fun A => renewCount B (u.slice B t s g S c bs) T K (switchRanks T v A) t) ≤
      charge d S c s g bs T K E u := by
  obtain ⟨eq,m⟩ := adapt yes
  have low : s ≤ 46 := by cases bs <;> simp only [calendar] at dates <;> omega
  have ok (i) : ready (goal B t) s (S i) (clear c (u.initial g bs T K) i) := by
    unfold clear
    split
    · intro U _; trivial
    exact initial i
  have r := reducedAdmission (v:=v) (limits lim low _) h dates tbl pos ok m
  unfold Archive.slice at r ⊢
  rw [eq]
  refine r.trans_eq ?_
  simp only [reduced,Density.bill,charge,Archive.initial,totalEq]

#print axioms admit

theorem idleAnchor {d : Fin n → ℚ} (lim : Limits s S c d) {E : ℕ → ℕ → ℚ} (h : B≤44) (dates : calendar s bs)
    (hq : n≤q) (vr : Wave.valid q f)
    (tbl : table8 K.card (T.card-K.card) ≤ E K.card (T.card-K.card))
    (pos : 0≤E K.card (T.card-K.card))
    (initial : ∀ i,ready (goal B t) s (S i) (c i))
    (P : Ranks ↥T → Bonus n → (Fin n → Seed) → Prop)
    (event : ∀ A b x,x∈Fintype.piFinset S → P A b x →
      offered bs q f R (play ∘ shifts b x) (goal B (Coins.shift b t)) ∧
      (∀ i,(c i).hot=live (play (shifts b x i)) (goal B (Coins.shift b t)) s) ∧
      (∀ i,i∈K ↔ live (play (shifts b x i)) (goal B (Coins.shift b t)) 36=true) ∧
      terminalTrial B T K (switchRanks T v A) t b.1 x b.2)
    (g : ℕ) (M : Policies) :
    ∃ U : Finset (Archive n),
      (∀ u∈U,u.permitted bs g q f M T K R B t ∧ 0≤u.rate bs ∧
        compatible g u.masks u.tracks (terminalLane T K) bs u.rows ∧
        (∀ i,u.initial g bs T K i=.centered ↔ (c i).hot=true)) ∧
      avg (fun A => avg (fun b => ∑ x∈Fintype.piFinset S,Contacts.Masks.ind (P A b x))) ≤
        ∑ u∈U,u.rate bs * Idle.charge d S c s g bs T K E u := by
  let cond := fun j : Trial T => j.2.2∈Fintype.piFinset S ∧ P j.1 j.2.1 j.2.2
  let test := fun (j : Trial T) (u : Archive n) =>
    u.selected bs g q f M (terminalLane T K) R (play ∘ shifts j.2.1 j.2.2)
      (goal B (Coins.shift j.2.1 t)) ∧ u.admits B t s g c bs T K j.2.2
  have pay (j : Trial T) (k : cond j) : Pays (test j) (Archive.rate bs) := by
    obtain ⟨e,l,r,_⟩ := event j.1 j.2.1 j.2.2 k.1 k.2
    exact draw h dates hq vr e l r T g M
  obtain ⟨U,ok,meet⟩ := unite cond test _ pay
  refine ⟨U,?_,?_⟩
  · intro u hu
    obtain ⟨⟨j,_,v,w⟩,nn⟩ := ok u hu
    exact ⟨⟨j.2.1,j.2.2,v⟩,nn,w.2.2,anchor w⟩
  refine le_trans (byMean (B:=B) S U T K v t P (Archive.slice B t s g S c bs)
    (Archive.rate bs) (fun u hu => (ok u hu).2) ?_) ?_
  · intro A b x hx yes
    obtain ⟨W,faces,sum⟩ := meet (A,b,x) ⟨hx,yes⟩
    refine ⟨W,?_,sum⟩
    intro u hu
    obtain ⟨⟨inside,_,adm⟩,nn⟩ := faces u hu
    exact ⟨⟨inside,included adm hx,(event A b x hx yes).2.2.2⟩,nn⟩
  apply sum_le_sum
  intro u hu
  obtain ⟨⟨j,_,_,adm⟩,nn⟩ := ok u hu
  exact mul_le_mul_of_nonneg_left (Idle.admit lim h dates tbl pos initial adm) nn



variable {d : Fin n → ℚ}

theorem unusedNN (nn : ∀ i, 0 ≤ d i) (good : ∀ i,sound (c i)) (z : Lanes n) :
    0 ≤ Idle.total (fun i => (S i).card) c s d z := by
  rw [←totalEq]
  apply Account.totalNN
  · intro i
    rw [ceilingRate]
    split
    · exact zero_le_one
    exact nn i
  intro i
  rw [clear]
  split
  · intro b
    simp [Account.fee,Credit.fee]
  exact good i

theorem idleNN {E : ℕ → ℕ → ℚ} (nn : ∀ i, 0 ≤ d i)
    (pos : 0 ≤ E K.card (T.card-K.card)) (good : ∀ i,sound (c i)) :
    0 ≤ Idle.charge d S c s g bs T K E u := by
  unfold charge
  split
  · exact mul_nonneg (mul_nonneg (unusedNN nn good _)
      (prod_nonneg fun _ _ => traceNN)) pos
  exact le_rfl

def opening (d : Fin n → ℚ) (S : Fin n → Finset Seed) (c : Fin n → Account)
    (s : ℕ) (a : Lanes n) := Idle.total (fun i => (S i).card) c s d a

def idleTag (d : Fin n → ℚ) (S : Fin n → Finset Seed) (c : Fin n → Account) (s g : ℕ)
    (bs : List ℕ) (E : ℕ → ℕ → ℚ) (j : Tagged n) :=
  (j.2.rate bs * Idle.charge d S c s g bs j.1.all j.1.live E j.2) * markedRate bs j.2

theorem idleTagEq {E : ℕ → ℕ → ℚ} {H : Fin n → Bool} {j : Tagged n}
    (dates : calendar s bs) (ok : admittedForm bs g q f M H j) :
    idleTag d S c s g bs E j = opening d S c s (taggedStart g bs j) *
      (chainCost g bs (taggedRoute g bs j) * j.1.cost E) := by
  have sub : j.1.live⊆j.1.all := j.1.property
  unfold idleTag charge Archive.rate taggedRoute Archive.route
  rw [if_pos sub,routeCost ok.2.2.1 dates]
  have eq : markedRate bs j.2=rankPortion j.2.tracks j.2.masks bs := rfl
  rw [eq]
  unfold opening Idle.total taggedStart Archive.initial Teams.cost
  ring

theorem evaluateIdle (nn : ∀ i, 0 ≤ d i) {H : Fin n → Bool} {E : ℕ → ℕ → ℚ} {F : ℕ → Lanes n → ℚ}
    (dates : calendar s bs) (good : ∀ i,sound (c i))
    (low : ∀ z,0 ≤ F 36 z) (atEnd : ∀ t : Teams n,t.cost E ≤ F 36 t.final)
    (localFees : recurring g q f M F bs)
    (A : Finset (Lanes n)) (start : ∀ a : Lanes n,(∀ i,a i=.centered ↔ H i=true) → a∈A)
    (V : Finset (Tagged n)) (valid : ∀ j∈V,admittedForm bs g q f M H j) :
    ∑ j∈V,idleTag d S c s g bs E j ≤ ∑ a∈A,opening d S c s a * F s a := by
  have m (j) (hj : j∈V) := start (taggedStart g bs j) (valid j hj).2.2.2
  rw [←sum_fiberwise_of_maps_to m]
  apply sum_le_sum
  intro a _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (sweep (fun j : Tagged n => j.1.final) (fun j => j.1.cost E) low (fun j => atEnd j.1)
      dates localFees a (taggedRoute g bs) (V.filter (fun j => taggedStart g bs j=a)) ?_ ?_)
    (unusedNN nn good a))
  · rw [mul_sum]
    refine le_of_eq (sum_congr rfl ?_)
    intro j hj
    obtain ⟨p,e⟩ := mem_filter.mp hj
    rw [idleTagEq dates (valid j p),e]
  · intro j hj
    obtain ⟨p,e⟩ := mem_filter.mp hj
    rw [←e]
    exact actsOn dates (valid j p)
  exact fun i mi j mj => uniqueRows (valid i (mem_filter.mp mi).1) (valid j (mem_filter.mp mj).1)

#print axioms evaluateIdle

end Idle
end Coins.Account
namespace Coins.Account.Idle
open PhysicalRanks Paired Wide.Repair.Hybrid Paths
variable {bs : List ℕ} {us : Atlas (Fin n)} {m m' : Masks} {g : ℕ} {X Y : Tracks n}
    {z : Lanes n} {K T : Finset (Fin n)} {v : DrawRanks n} {S : Tape → Fin n → Finset Seed}
    {t : Tape} {c : Fin n → Account} {a : Fin n → Contacts.Path} {q f : ℕ}
    {R : Ranks (Fin n)} {p : Choose (Fin n)} {M : Policies} {u : Archive n}
    {x : Fin n → Seed} {b : Bonus n}

variable {Dens : Tape → Fin n → ℚ}

theorem idleTight {E : ℕ → ℕ → ℚ} (h : B≤44) (dates : calendar s bs)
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
        avg (fun v => avg (fun t => ∑ u∈U v t,u.rate bs * Idle.charge (Dens t) (S t) (C t) s g bs T K E u)) := by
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
  choose U pass bound using fun v t => idleAnchor (lim t) h dates hq vr tbl pos (initial t)
    (requests s B q f bs T K H v t) (offer v t) g M
  refine ⟨U,?_,?_⟩
  · intro v t u m
    simpa only [hot] using pass v t u m
  rw [refreshed' S ok inv (qualifies s B q f bs T K H) T]
  exact avgMono fun v => avgMono fun t => bound v t

theorem idleMerge {E : ℕ → ℕ → ℚ} (h : B≤44) (dates : calendar s bs)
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
        avg (fun t => ∑ u∈V,(u.rate bs * Idle.charge (Dens t) (S t) (C t) s g bs T K E u) * markedRate bs u) := by
  obtain ⟨U,pass,bound⟩ := idleTight h dates hq vr tbl pos ok inv H C initial hot lim g M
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
    (fun u => u.rate bs * Idle.charge (Dens t) (S t) (C t) s g bs T K E u) ?_ ?_ ?_ ?_
  · exact fun v u hu => (cover u).mpr ⟨v,t,hu⟩
  · intro u hu
    exact mul_nonneg (forms u hu).2.1 (idleNN (lim t).nn pos
      (fun i => validSound (initial t i _ (Subset.refl _)) low))
  · intro u hu d hd
    obtain ⟨v,k⟩ := (forms u hu).1
    rw [k.1,fullMask,if_neg hd]
  exact fun v u hu => (erase (pass v t u hu).1).1

theorem idleTeams {E : ℕ → ℕ → ℚ} (h : B≤44) (dates : calendar s bs)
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
        avg (fun t => ∑ u∈V,(u.2.rate bs * Idle.charge (Dens t) (S t) (C t) s g bs u.1.all u.1.live E u.2) *
          markedRate bs u.2) := by
  choose U pass le using fun i : Teams n => idleMerge (K:=i.live) (T:=i.all)
    h dates hq vr (E:=E) (tbl i) (pos i) ok inv H C initial hot lim g M
  refine ⟨D.sigma U,?_,?_⟩
  · rintro ⟨i,u⟩ hu
    exact pass i u (mem_sigma.mp hu).2
  refine le_trans (allTeams' D S (fun i z => qualifies s B q f bs i.all i.live H z.1 z.2.1 z.2.2)) ?_
  refine (sum_le_sum fun i _ => le i).trans ?_
  rw [←meanSpl]
  apply avgMono;intro t
  rw [sum_sigma]

theorem idleRollup {E : ℕ → ℕ → ℚ} {F : ℕ → Lanes n → ℚ}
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
      avg (fun t => ∑ a∈A,opening (Dens t) (S t) (C t) s a * F s a) := by
  obtain ⟨V,legal,bound⟩ := idleTeams h dates hq vr D tbl pos ok inv H C initial hot lim g M
  have early : s≤36 := by cases bs <;> simp only [calendar] at dates <;> omega
  exact bound.trans (avgMono fun t =>
    evaluateIdle (lim t).nn dates (fun i => validSound (initial t i _ (Subset.refl _)) early)
      low atEnd localFees A start V legal)

open Rolling Colors
theorem idleRolling {E : ℕ → ℕ → ℚ} {T : ℕ → Table} {L : ℕ → Rolling.Step}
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
      avg (fun t => ∑ a∈A,opening (Dens t) (S t) (C t) s a * rescale T s a) := by
  exact idleRollup h dates hq vr D tbl pos ok inv H C initial hot lim g M
    (fun _ => mul_nonneg (Nat.cast_nonneg _) (nn _ _)) atEnd (byStep dates nn accept step) A start

#print axioms idleTight
#print axioms idleMerge
#print axioms idleTeams
#print axioms idleRollup
#print axioms idleRolling

end Coins.Account.Idle

namespace Coins.Account.CarrierEncode
open Paired PhysicalRanks Paths CarrierPaid Coins.Account.CarrierFits
open Coins.Account.CarrierAlign Coins.Account.CarrierValid Coins.Account.CarrierFirst
open Coins.Account.CarrierEvent
open Forest.Physical.CarrierBridge
variable {n s j B q f : ℕ} {k : Fin 3} {J : Type} [Fintype J]
open Rolling Colors CarrierTapePaid CarrierClose

open CarrierSupply CarrierRolled CarrierAccept

/-- Price conditioned on earlier ranks, owners, and lane densities.
All inactive lanes retain their actual seed count. -/
def idleRate (d : Tape → Fin n → ℚ) (S : Tape → Fin n → Finset Seed)
    (C : Tape → Fin n → Account) (H : Fin n → Bool) (s : ℕ) (L : ℕ → Rolling.Step) :=
  avg (fun t => ∑ a ∈ startSet H, Idle.opening (d t) (S t) (C t) s a * rescale (rolled L) s a)

theorem idleBins (h4 : s%4=0) (hs : s ≤ 36) (hB : B ≤ s) (h26 : B ≤ 26) (hj : j < s)
    (P : Occurrence) (S : J → Tape → Fin n → Finset Seed)
    (H : J → Fin n → Bool) (O : J → Finset (PrefixCode n))
    (suf : ∀ b x, P k n b x → HighSource.suffix k n x j b)
    (cover : ∀ b x, P k n b x → ∀ vs, (∀ i, firstContact k B x (b i) (vs i)) →
      ∃ a, frontFits B s (S a) (H a) (O a) (b,x) vs)
    (C : J → Tape → Fin n → Account) (acc : Accounts' n s B S H C)
    (d : J → Tape → Fin n → ℚ) (lim : ∀ i t, Limits s (S i t) (C i t) (d i t))
    (wave : WaveCap n q f)
    (g : ℕ) (M : Policies) (W : ℕ → Rolling.Census → CarrierAccept.Shape → ℚ)
    (bound : ∀ d∈datesFrom s, CarrierSupply.BinBound (n:=n) g q f d M (W d)) :
    occurrenceCost P k n ≤ Load.unitCap k *
      ((∑ i, idleRate (d i) (S i) (C i) (H i) s (fun b => (binTable n (W b)).step b) *
        Fintype.card Tape * (O i).card) / Fintype.card Ticket) / Fintype.card (Bucket n) := by
  let L := fun b => (binTable n (W b)).step b
  refine frontPrice (q:=q) (f:=f) h4 hs hB h26 hj P S H O
    (fun i => idleRate (d i) (S i) (C i) (H i) s L) suf cover ?_
  intro i
  have accept : ∀ b∈datesFrom s,Colors.accepts (n:=n) g q f b M (L b) :=
    accept_of_menu (canonicalMenu fun b => binTable n (W b)) (fun b => binTable n (W b))
      (fun _ _ => List.mem_singleton_self _)
      (fun b _ => canonicalCovers (fun b => binTable n (W b)) b)
      (fun b m => suppliesOf (bound b m))
  exact Idle.idleRolling (E:=endTariff) (T:=rolled L) (L:=L) (by omega : B ≤ 44)
    (calendarFrom h4 hs) wave.hq wave.vr univ
    (fun _ => _root_.le_max_left _ _) (fun _ => _root_.le_max_right _ _)
    (acc.ok i) (acc.inv i) (H i) (C i) (acc.initial i) (acc.hot i) (lim i) g M
    (rolledGood L) (tariffEnd (rolledGood L) (fun k h _ => rolledPay L k h))
    accept (rolledSteps L h4 hs) (startSet (H i)) (startMem (H i))

#print axioms idleBins
end Coins.Account.CarrierEncode

end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
