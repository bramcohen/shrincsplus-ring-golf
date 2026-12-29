import Uniform2754ChainThreeNamedRevised
import Uniform2754ChainThreeNamedAnchor
import Uniform2754ChainThreeNamedEvaluate
import Uniform2754ChainThreeReturnCharge

/-!
New module (no old counterpart). R2–R3 of the revised named chain
(`docs/reduction/Uniform2754WorkerThreeUnitReturn.md` §§2–3). The admission at the revised
price (`Named.radmit`) is carried through the anchor and the chain sweep. Every leg is charged
`ReturnCharge.revised`, the leg charge with the revised one-word rates. This is a partial-block
quote. It is not the full `tripleRows` bound.

* `revisedNN`, `rchainCost`, `rrouteCost`: `routeCost` at the revised rates. Along an archive
  route, the product of the revised leg charges is `rateAt · ∏ rtraceRate · rankPortion`.
* `rrecurring`, `rsweep`: `recurring` and `sweep` with revised leg charges.
* `Named.ranchor`: `Named.anchor` with `Named.radmit`.
* `Named.rtag`, `Named.rtagEq`, `Named.revaluate`: `Named.tag`, `Named.tagEq` and
  `Named.evaluate` with `rcharge`, `rrouteCost` and `rsweep`.

Hypotheses are those of the old statements with `recurring` replaced by `rrecurring`. They are
jointly satisfiable in the same way. `rrecurring` is what R4 proves from the supplies, through
`ReturnCharge.binCharge`.
-/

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
set_option Elab.async false
variable {n B s : ℕ}

namespace Coins.Account
open PhysicalRanks Paired Wide.Repair.Hybrid Paths

theorem revisedNN (g d : ℕ) (u : Leg n) : 0 ≤ ReturnCharge.revised g d u := by
  refine mul_nonneg (mul_nonneg (Leg.chargeNN ..) (prod_nonneg (fun _ _ => roneNN ..))) ?_
  unfold Leg.rankMass
  split
  · unfold avg
    exact div_nonneg (sum_nonneg fun _ _ => by unfold Contacts.Masks.ind;split <;> norm_num)
      (Nat.cast_nonneg _)
  exact le_rfl

/-- `chainCost` with revised leg charges. -/
def rchainCost (g : ℕ) : List ℕ → List (Leg n) → ℚ
  | [],[] => 1
  | d::ds,u::us => ReturnCharge.revised g d u * rchainCost g ds us
  | _,_ => 0

variable {bs : List ℕ} {us : Atlas (Fin n)} {m : Masks} {g : ℕ} {X : Tracks n} {z : Lanes n}

/-- `routeCost` at the revised rates. -/
theorem rrouteCost (ok : compatible g m X z bs us) (dates : calendar s bs) :
    rchainCost g bs (blocksOf g m X z bs us) =
      rateAt m bs us * (∏ i,rtraceRate g m X z i bs us) * rankPortion X m bs := by
  induction bs generalizing s us with
  | nil =>
    cases us with
    | nil => simp [rchainCost,blocksOf,rateAt,rtraceRate,rankPortion,columns]
    | cons => simp [compatible] at ok
  | cons d ds ih =>
    cases us with
    | nil => simp [compatible] at ok
    | cons y ys =>
      rw [blocksOf,rchainCost,ih ok.2 dates.2.2,rateAt,
        rankShift (z:=backward g m X z ds ys) dates y]
      simp only [rtraceRate,prod_mul_distrib,ReturnCharge.revised,Leg.visits]
      ring

variable {q f : ℕ} {M : Policies}

/-- `recurring` with revised leg charges. -/
def rrecurring (g q f : ℕ) (M : Policies) (F : ℕ → Lanes n → ℚ) (bs : List ℕ) :=
  ∀ d∈bs,∀ a : Lanes n,∀ U : Finset (Leg n),
    (∀ u∈U,u.source g d=a ∧ u.valid g q f d M) →
      (∑ u∈U,ReturnCharge.revised g d u * F (d+4) u.next) ≤ F d a

/-- `sweep` with revised leg charges. -/
theorem rsweep {I : Type} (z : I → Lanes n) (B : I → ℚ)
    {F : ℕ → Lanes n → ℚ} (base : ∀ l,0 ≤ F 36 l)
    (atEnd : ∀ i,B i ≤ F 36 (z i))
    (dates : calendar s bs) (step : rrecurring g q f M F bs)
    (a : Lanes n) (paths : I → List (Leg n)) (S : Finset I)
    (ok : ∀ i∈S,chainOK g q f M (z i) bs (paths i) a)
    (inj : ∀ i∈S,∀ j∈S,z i=z j → paths i=paths j → i=j) :
    ∑ i∈S,rchainCost g bs (paths i)*B i ≤ F s a := by
  induction bs generalizing s a paths S with
  | nil =>
    have trivial (i) (hi : i∈S) : paths i=[] ∧ a=z i := by
      have h := ok i hi
      cases k : paths i with
      | nil => exact ⟨rfl,by rw [k] at h;exact h⟩
      | cons => simp [k,chainOK] at h
    rw [calendar] at dates
    subst s
    rcases S.eq_empty_or_nonempty with e|⟨i,hi⟩
    · rw [e,sum_empty];exact base _
    have k := trivial i hi
    rw [sum_eq_single_of_mem i hi, k.1, rchainCost, one_mul, k.2]
    · exact atEnd _
    intro j hj ne
    obtain ⟨p,q⟩ := trivial j hj
    exact False.elim (ne (inj j hj i hi (q.symm.trans k.2) (p.trans k.1.symm)))
  | cons d ds ih =>
    obtain ⟨rfl,stop,tail⟩ := dates
    let head := fun i => (paths i).headD (blankLeg n)
    let U := S.image head
    have parts (i) (hi : i∈S) :
        paths i=head i::(paths i).tail ∧ (head i).source g d=a ∧
          (head i).valid g q f d M ∧ chainOK g q f M (z i) ds (paths i).tail (head i).next := by
      have h := ok i hi
      unfold head
      cases k : paths i with
      | nil => simp [k,chainOK] at h
      | cons y ys => rw [k] at h;exact ⟨rfl,h⟩
    have valid (u) (hu : u∈U) : u.source g d=a ∧ u.valid g q f d M := by
      obtain ⟨i,m,rfl⟩ := mem_image.mp hu
      exact ⟨(parts i m).2.1,(parts i m).2.2.1⟩
    refine le_trans ?_ (step d List.mem_cons_self a U valid)
    rw [←sum_fiberwise_of_maps_to (show ∀ i∈S,head i∈U from fun i hi => mem_image_of_mem head hi)]
    apply sum_le_sum
    intro u hu
    have more : rrecurring g q f M F ds := fun j hj => step j (List.mem_cons_of_mem _ hj)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (ih tail more u.next (fun i => (paths i).tail)
      (S.filter (fun i => head i=u)) ?_ ?_) (revisedNN ..))
    · rw [mul_sum]
      refine le_of_eq (sum_congr rfl ?_)
      intro i hi
      obtain ⟨m,j⟩ := mem_filter.mp hi
      conv_lhs => rw [(parts i m).1,rchainCost,j,mul_assoc]
    · intro i hi
      obtain ⟨m,j⟩ := mem_filter.mp hi
      rw [←j];exact (parts i m).2.2.2
    intro i hi j hj r eq
    obtain ⟨mi,ei⟩ := mem_filter.mp hi
    obtain ⟨mj,ej⟩ := mem_filter.mp hj
    apply inj i mi j mj r
    exact (parts i mi).1.trans ((congrArg₂ List.cons (ei.trans ej.symm) eq).trans (parts j mj).1.symm)

variable {K T : Finset (Fin n)} {v : DrawRanks n} {S : Fin n → Finset Seed}
    {t : Tape} {c : Fin n → Account} {R : Ranks (Fin n)}

open Coins.Density
local instance : DecidableEq Coins.Account := Classical.typeDecidableEq _

namespace Named

/-- `Named.anchor` with `Named.radmit`. -/
theorem ranchor {d : Fin n → ℚ} (lim : Limits s S c d) {E : ℕ → ℕ → ℚ} (h : B≤44)
    (dates : calendar s bs) (hq : n≤q) (vr : Wave.valid q f)
    (tbl : table8 K.card (T.card-K.card) ≤ E K.card (T.card-K.card))
    (pos : 0≤E K.card (T.card-K.card))
    (initial : ∀ i,ready (goal B t) s (S i) (c i))
    (P : Ranks ↥T → Bonus n → (Fin n → Seed) → Prop)
    (event : ∀ A b x,x∈Fintype.piFinset S → P A b x →
      offered bs q f R (play ∘ shifts b x) (goal B (Coins.shift b t)) ∧
      (∀ i,(c i).hot=live (play (shifts b x i)) (goal B (Coins.shift b t)) s) ∧
      (∀ i,i∈K ↔ live (play (shifts b x i)) (goal B (Coins.shift b t)) 36=true) ∧
      terminalTrial B T K (switchRanks T v A) t b.1 x b.2)
    (g : ℕ) (M : Policies)
    {Nm : Finset (Fin n)} {Rf : Fin n → Lane → ℚ}
    (cold : ∀ i∈Nm,(c i).hot = false)
    (certs : ∀ i∈Nm,∀ p : Lane,p ≠ .none → p ≠ .a → p ≠ .centered →
      FirstUse (goal B t) (S i) s (earliest s p) (Rf i p))
    (excl : ∀ (j : Trial T) (u : Archive n),j.2.2∈Fintype.piFinset S → P j.1 j.2.1 j.2.2 →
      u.selected bs g q f M (terminalLane T K) R (play ∘ shifts j.2.1 j.2.2)
        (goal B (Coins.shift j.2.1 t)) →
      u.admits B t s g c bs T K j.2.2 → ∀ i∈Nm,u.initial g bs T K i ≠ .a) :
    ∃ U : Finset (Archive n),
      (∀ u∈U,u.permitted bs g q f M T K R B t ∧ 0≤u.rate bs ∧
        compatible g u.masks u.tracks (terminalLane T K) bs u.rows ∧
        (∀ i,u.initial g bs T K i=.centered ↔ (c i).hot=true)) ∧
      avg (fun A => avg (fun b => ∑ x∈Fintype.piFinset S,Contacts.Masks.ind (P A b x))) ≤
        ∑ u∈U,u.rate bs * rcharge Nm Rf d S c s g bs T K E u := by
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
    exact ⟨⟨j.2.1,j.2.2,v⟩,nn,w.2.2,Account.anchor w⟩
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
  obtain ⟨⟨j,cj,sel,adm⟩,nn⟩ := ok u hu
  have cert : ∀ i∈Nm,u.initial g bs T K i ≠ .none →
      FirstUse (goal B t) (S i) s (earliest s (u.initial g bs T K i))
        (Rf i (u.initial g bs T K i)) := by
    intro i hn hp
    refine certs i hn _ hp (excl j u cj.1 cj.2 sel adm i hn) ?_
    intro e
    have hot := (Account.anchor adm i).mp e
    rw [cold i hn] at hot
    exact Bool.false_ne_true hot
  exact mul_le_mul_of_nonneg_left (radmit lim h dates tbl pos initial adm cold cert) nn

variable {Nm : Finset (Fin n)} {Rf : Fin n → Lane → ℚ} {d : Fin n → ℚ}

/-- `Named.tag` with the revised charge. -/
def rtag (Nm : Finset (Fin n)) (Rf : Fin n → Lane → ℚ) (d : Fin n → ℚ)
    (S : Fin n → Finset Seed) (c : Fin n → Account) (s g : ℕ) (bs : List ℕ)
    (E : ℕ → ℕ → ℚ) (j : Tagged n) :=
  (j.2.rate bs * rcharge Nm Rf d S c s g bs j.1.all j.1.live E j.2) * markedRate bs j.2

theorem rtagEq {E : ℕ → ℕ → ℚ} {H : Fin n → Bool} {j : Tagged n}
    (dates : calendar s bs) (ok : admittedForm bs g q f M H j) :
    rtag Nm Rf d S c s g bs E j = opening Nm Rf d S c s (taggedStart g bs j) *
      (rchainCost g bs (taggedRoute g bs j) * j.1.cost E) := by
  have sub : j.1.live⊆j.1.all := j.1.property
  unfold rtag rcharge Archive.rate taggedRoute Archive.route
  rw [if_pos sub,rrouteCost ok.2.2.1 dates]
  have eq : markedRate bs j.2=rankPortion j.2.tracks j.2.masks bs := rfl
  rw [eq]
  unfold opening taggedStart Archive.initial Teams.cost
  ring

/-- `Named.evaluate` at the revised rates. -/
theorem revaluate (nn : ∀ i,0 ≤ d i) (rfnn : ∀ i∈Nm,∀ p,0 ≤ Rf i p) {H : Fin n → Bool}
    {E : ℕ → ℕ → ℚ} {F : ℕ → Lanes n → ℚ}
    (dates : calendar s bs) (good : ∀ i,sound (c i))
    (low : ∀ z,0 ≤ F 36 z) (atEnd : ∀ t : Teams n,t.cost E ≤ F 36 t.final)
    (localFees : rrecurring g q f M F bs)
    (A : Finset (Lanes n)) (start : ∀ a : Lanes n,(∀ i,a i=.centered ↔ H i=true) → a∈A)
    (V : Finset (Tagged n)) (valid : ∀ j∈V,admittedForm bs g q f M H j) :
    ∑ j∈V,rtag Nm Rf d S c s g bs E j ≤ ∑ a∈A,opening Nm Rf d S c s a * F s a := by
  have m (j) (hj : j∈V) := start (taggedStart g bs j) (valid j hj).2.2.2
  rw [←sum_fiberwise_of_maps_to m]
  apply sum_le_sum
  intro a _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (rsweep (fun j : Tagged n => j.1.final) (fun j => j.1.cost E) low (fun j => atEnd j.1)
      dates localFees a (taggedRoute g bs) (V.filter (fun j => taggedStart g bs j=a)) ?_ ?_)
    (openingNN nn good rfnn a))
  · rw [mul_sum]
    refine le_of_eq (sum_congr rfl ?_)
    intro j hj
    obtain ⟨p,e⟩ := mem_filter.mp hj
    rw [rtagEq dates (valid j p),e]
  · intro j hj
    obtain ⟨p,e⟩ := mem_filter.mp hj
    rw [←e]
    exact actsOn dates (valid j p)
  exact fun i mi j mj => uniqueRows (valid i (mem_filter.mp mi).1) (valid j (mem_filter.mp mj).1)

end Named
end Coins.Account

#print axioms Coins.Account.revisedNN
#print axioms Coins.Account.rrouteCost
#print axioms Coins.Account.rsweep
#print axioms Coins.Account.Named.ranchor
#print axioms Coins.Account.Named.rtagEq
#print axioms Coins.Account.Named.revaluate
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
