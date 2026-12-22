import Uniform2754OrderedStartMixed
import Uniform2754ChainRepairPhysicalEvaluate
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option Elab.async false
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}

namespace Coins.Account.Opening
open PhysicalRanks Paired Wide.Repair.Hybrid Paths
variable {bs : List ℕ} {us : Atlas (Fin n)} {m m' : Masks} {g : ℕ} {X Y : Tracks n}
    {z : Lanes n} {K T : Finset (Fin n)} {v : DrawRanks n} {S : Fin n → Finset Seed}
    {t : Tape} {c : Fin n → Account} {a : Fin n → Contacts.Path} {q f : ℕ}
    {R : Ranks (Fin n)} {p : Choose (Fin n)} {M : Policies} {u : Archive n}
    {x : Fin n → Seed} {b : Bonus n}

open Coins.Density
variable {fee : Lanes n → ℚ}

/-- A fee can depend on the entire vector of opening lanes. All later charges
still use the same archive and the same terminal team. -/
def charge (fee : Lanes n → ℚ) (g : ℕ) (bs : List ℕ)
    (T K : Finset (Fin n)) (E : ℕ → ℕ → ℚ) (u : Archive n) :=
  if K ⊆ T then fee (lane u g bs T K) * (∏ i, rate u g bs T K i) *
    E K.card (T.card-K.card) else 0

theorem chargeNN {E : ℕ → ℕ → ℚ} (nn : ∀ z, 0 ≤ fee z)
    (pos : 0 ≤ E K.card (T.card-K.card)) :
    0 ≤ charge fee g bs T K E u := by
  unfold charge
  split
  · exact mul_nonneg (mul_nonneg (nn _) (prod_nonneg fun _ _ => traceNN)) pos
  exact le_rfl

def Covers (B s : ℕ) (t : Tape) (S : Fin n → Finset Seed) (c : Fin n → Account)
    (fee : Lanes n → ℚ) (bs : List ℕ) : Prop :=
  ∀ {g : ℕ} {T K : Finset (Fin n)} {E : ℕ → ℕ → ℚ}
    {u : Archive n} {x : Fin n → Seed} {v : DrawRanks n},
    table8 K.card (T.card-K.card) ≤ E K.card (T.card-K.card) →
    0 ≤ E K.card (T.card-K.card) → u.admits B t s g c bs T K x →
    avg (fun A => renewCount B (u.slice B t s g S c bs) T K (switchRanks T v A) t) ≤
      charge fee g bs T K E u

def openingProduct (M : Finset (Fin n)) (R : Fin n → Lane → ℚ)
    (S : Fin n → Finset Seed) (c : Fin n → Account) (s : ℕ) (d : Fin n → ℚ)
    (z : Lanes n) := ∏ i, mixed M R S c s d i (z i)

theorem mixedCovers (M : Finset (Fin n)) (R : Fin n → Lane → ℚ)
    (d : Fin n → ℚ) (h : B ≤ 44) (dates : calendar s bs)
    (initial : ∀ i ∉ M, ready (goal B t) s (S i) (c i))
    (nn : ∀ i ∉ M, 0 ≤ d i)
    (small : ∀ i ∉ M, c i = .ordinary .fresh → Coins.Density.bounded s (S i) (d i))
    (marker : ∀ {u : Archive n} {g : ℕ} {T K : Finset (Fin n)} {x : Fin n → Seed},
      u.admits B t s g c bs T K x → K ⊆ T → ∀ i ∈ M,
      Entry (goal B t) (u.slice B t s g S c bs) T K i
        (R i (lane u g bs T K i) * rate u g bs T K i)) :
    Covers B s t S c (openingProduct M R S c s d) bs := by
  intro g T K E u x v tbl pos yes
  exact mixedAdmission M R d h dates yes tbl pos initial nn small (marker yes)

theorem mixedNN (M : Finset (Fin n)) (R : Fin n → Lane → ℚ)
    (d : Fin n → ℚ) (hs : s ≤ 36)
    (initial : ∀ i ∉ M, ready (goal B t) s (S i) (c i))
    (nn : ∀ i ∉ M, 0 ≤ d i) (marker : ∀ i ∈ M, ∀ l, 0 ≤ R i l)
    (z : Lanes n) : 0 ≤ openingProduct M R S c s d z := by
  unfold openingProduct
  apply prod_nonneg
  intro i _
  unfold mixed
  split
  · exact marker i (by assumption) _
  rename_i hi
  unfold Coins.Density.debit
  split
  · exact mul_nonneg (nn i hi) (by positivity)
  exact solvent (validSound (initial i hi _ (Subset.refl _)) hs) _ _ _

theorem feeAnchor (cover : Covers B s t S c fee bs) {E : ℕ → ℕ → ℚ} (h : B≤44) (dates : calendar s bs)
    (hq : n≤q) (vr : Wave.valid q f)
    (tbl : table8 K.card (T.card-K.card) ≤ E K.card (T.card-K.card))
    (pos : 0≤E K.card (T.card-K.card))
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
        ∑ u∈U,u.rate bs * charge fee g bs T K E u := by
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
  exact mul_le_mul_of_nonneg_left (cover tbl pos adm) nn


#print axioms mixedCovers
#print axioms mixedNN
#print axioms feeAnchor

def chargeTag (fee : Lanes n → ℚ) (g : ℕ)
    (bs : List ℕ) (E : ℕ → ℕ → ℚ) (j : Tagged n) :=
  (j.2.rate bs * charge fee g bs j.1.all j.1.live E j.2) * markedRate bs j.2

theorem chargeTagEq {E : ℕ → ℕ → ℚ} {H : Fin n → Bool} {j : Tagged n}
    (dates : calendar s bs) (ok : admittedForm bs g q f M H j) :
    chargeTag fee g bs E j = fee (taggedStart g bs j) *
      (chainCost g bs (taggedRoute g bs j) * j.1.cost E) := by
  have sub : j.1.live⊆j.1.all := j.1.property
  unfold chargeTag charge Archive.rate taggedRoute Archive.route
  rw [if_pos sub,routeCost ok.2.2.1 dates]
  have eq : markedRate bs j.2=rankPortion j.2.tracks j.2.masks bs := rfl
  rw [eq]
  unfold taggedStart Archive.initial Teams.cost lane rate
  ring

theorem evaluateFee (nn : ∀ z, 0 ≤ fee z) {H : Fin n → Bool} {E : ℕ → ℕ → ℚ} {F : ℕ → Lanes n → ℚ}
    (dates : calendar s bs)
    (low : ∀ z,0 ≤ F 36 z) (atEnd : ∀ t : Teams n,t.cost E ≤ F 36 t.final)
    (localFees : recurring g q f M F bs)
    (A : Finset (Lanes n)) (start : ∀ a : Lanes n,(∀ i,a i=.centered ↔ H i=true) → a∈A)
    (V : Finset (Tagged n)) (valid : ∀ j∈V,admittedForm bs g q f M H j) :
    ∑ j∈V,chargeTag fee g bs E j ≤ ∑ a∈A,fee a * F s a := by
  have m (j) (hj : j∈V) := start (taggedStart g bs j) (valid j hj).2.2.2
  rw [←sum_fiberwise_of_maps_to m]
  apply sum_le_sum
  intro a _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (sweep (fun j : Tagged n => j.1.final) (fun j => j.1.cost E) low (fun j => atEnd j.1)
      dates localFees a (taggedRoute g bs) (V.filter (fun j => taggedStart g bs j=a)) ?_ ?_)
    (nn a))
  · rw [mul_sum]
    refine le_of_eq (sum_congr rfl ?_)
    intro j hj
    obtain ⟨p,e⟩ := mem_filter.mp hj
    rw [chargeTagEq dates (valid j p),e]
  · intro j hj
    obtain ⟨p,e⟩ := mem_filter.mp hj
    rw [←e]
    exact actsOn dates (valid j p)
  exact fun i mi j mj => uniqueRows (valid i (mem_filter.mp mi).1) (valid j (mem_filter.mp mj).1)

#print axioms evaluateFee
end Coins.Account.Opening
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
