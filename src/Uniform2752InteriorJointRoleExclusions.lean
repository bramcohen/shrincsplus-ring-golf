import Uniform2752InteriorJointExtraExclude
import Uniform2752InteriorJointRequestAway
import Uniform2752InteriorJointFirstIndices
import Uniform2752InteriorJointCrossingSlot

/-! JointRoleExclusions2752. Prefix-computable 5-role exclusion sets with
cardinality and agrees-extension avoidance for `6.2.2.11`. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.BandOrder
open Finset Labels.Replay
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

/-- The five physical contact roles in a joint history prefix. -/
inductive SiteRole where
  | extraArrival (a s l : ℕ)
  | preFirst (t s : ℕ)
  | firstMarker (a s l : ℕ)
  | postFirst (t s : ℕ)
  | guard
deriving DecidableEq

/-- Deduction target for each of the five physical roles. -/
def SiteRole.deduction (c_at : ℕ → ℕ) (e_at : ℕ → ℕ) : SiteRole → ℕ
  | .extraArrival a _ l => c_at a + l
  | .preFirst t _ => c_at (4 * (t / 4))
  | .firstMarker a s l => (if s ≤ a + 10 then c_at a else c_at a - e_at a) + l
  | .postFirst t _ => c_at (4 * (t / 4) + 4)
  | .guard => 0

/-- A prefix-determined excluded label set valid across all `agrees` extensions. -/
structure RoleExclusion {ι Λ Ω : Type} (S : Finset ι) (rank : ι → ℕ)
    (labs : Ω → ι → Λ) (y : ι) (f : ι → Λ) (d : ℕ) where
  E : Finset Λ
  enough : d ≤ E.card
  avoid : ∀ z : Ω, agrees S rank y f (labs z) → labs z y ∉ E

variable {ι Λ τ Ω : Type} [DecidableEq Λ]

/-- Build a `RoleExclusion` from a past-keyed token set `P` via `prefixAvoid`. -/
def roleExclusionOfKeys {S : Finset ι} {rank : ι → ℕ} {labs : Ω → ι → Λ}
    {y : ι} {f : ι → Λ} {d : ℕ} {P : Finset τ} {key : τ → Λ ⊕ ι}
    (past : PastKeys S rank y P key) (count : d ≤ P.card)
    (live : ∃ z, agrees S rank y f (labs z) ∧ Set.InjOn (tokenName key (labs z)) ↑P)
    (avoid : ∀ z, agrees S rank y f (labs z) →
      ∀ p ∈ P, tokenName key (labs z) p ≠ labs z y) :
    RoleExclusion S rank labs y f d where
  E := P.image (tokenName key f)
  enough := (prefixAvoid labs d past count live avoid).1
  avoid := (prefixAvoid labs d past count live avoid).2

/-- Build a `RoleExclusion` when a prefix-determined set `E` coincides with a
per-extension excluded set `E_ext z` on every agreeing extension. -/
def roleExclusionOfExt {S : Finset ι} {rank : ι → ℕ} {labs : Ω → ι → Λ}
    {y : ι} {f : ι → Λ} {d : ℕ} (E : Finset Λ) (E_ext : Ω → Finset Λ)
    (live : ∃ z, agrees S rank y f (labs z))
    (same : ∀ z, agrees S rank y f (labs z) → E = E_ext z)
    (bound : ∀ z, agrees S rank y f (labs z) → d ≤ (E_ext z).card ∧ labs z y ∉ E_ext z) :
    RoleExclusion S rank labs y f d where
  E := E
  enough := by
    obtain ⟨z, hz⟩ := live
    rw [same z hz]
    exact (bound z hz).1
  avoid z hz := by
    rw [same z hz]
    exact (bound z hz).2

/-- Role 1: Extra arrival in block `a` at date `s` with `X.card` earlier extras. -/
def extraRoleExclusion {S : Finset ι} {rank : ι → ℕ} {labs : Ω → ι → Λ}
    {y : ι} {f : ι → Λ} {a s : ℕ}
    (Ckeys : Finset τ) (ckey : τ → Λ ⊕ ι) (X : Finset ι)
    (pastC : PastKeys S rank y Ckeys ckey)
    (pastX : ∀ x ∈ X, x ∈ S ∧ rank x < rank y)
    (live : ∃ z, agrees S rank y f (labs z))
    (tape : Ω → Tape Λ) (target : Ω → ℕ → Fin 2049) (date : ι → ℕ)
    (center : ∀ z, agrees S rank y f (labs z) →
      centered (tape z) (target z) a (Ckeys.image (tokenName ckey (labs z))))
    (now : ∀ z, agrees S rank y f (labs z) → ExtraAt (tape z) (target z) a s (labs z y))
    (prev : ∀ z, agrees S rank y f (labs z) →
      ∀ x ∈ X, ExtraAt (tape z) (target z) a (date x) (labs z x))
    (ties : ∀ z, agrees S rank y f (labs z) →
      ∀ u ∈ X, ∀ v ∈ X, date u = date v → labs z u = labs z v → u = v)
    (earlier : ∀ z, agrees S rank y f (labs z) →
      ∀ x ∈ X, date x < s ∨ date x = s ∧ labs z x ≠ labs z y)
    (cCard : ℕ)
    (cSize : ∀ z, agrees S rank y f (labs z) →
      cCard ≤ (Ckeys.image (tokenName ckey (labs z))).card) :
    RoleExclusion S rank labs y f (cCard + X.card) := by
  let E := Ckeys.image (tokenName ckey f) ∪ X.image f
  let E_ext := fun z => Ckeys.image (tokenName ckey (labs z)) ∪ X.image (labs z)
  refine roleExclusionOfExt E E_ext live ?_ ?_
  · intro z hz
    have hC := pastImage pastC hz
    have hX : X.image f = X.image (labs z) :=
      Finset.image_congr fun x hx => hz x (pastX x hx).1 (pastX x hx).2
    simp only [E, E_ext, hC, hX]
  · intro z hz
    obtain ⟨cardEq, out⟩ := extraExclude (Ckeys.image (tokenName ckey (labs z))) X date (labs z)
      (center z hz) (now z hz) (prev z hz) (ties z hz) (earlier z hz)
    refine ⟨?_, out⟩
    dsimp only [E_ext]
    rw [cardEq]
    exact Nat.add_le_add_right (cSize z hz) X.card

/-- Role 2: Pre-first request (`t < j`) excludes the block-start center set `C_f(a)`. -/
def preFirstRoleExclusion {S : Finset ι} {rank : ι → ℕ} {labs : Ω → ι → Λ}
    {y : ι} {f : ι → Λ} {cCard : ℕ}
    (Ckeys : Finset τ) (ckey : τ → Λ ⊕ ι)
    (pastC : PastKeys S rank y Ckeys ckey)
    (live : ∃ z, agrees S rank y f (labs z))
    (cSize : ∀ z, agrees S rank y f (labs z) →
      cCard ≤ (Ckeys.image (tokenName ckey (labs z))).card)
    (away : ∀ z, agrees S rank y f (labs z) →
      labs z y ∉ Ckeys.image (tokenName ckey (labs z))) :
    RoleExclusion S rank labs y f cCard :=
  roleExclusionOfExt (Ckeys.image (tokenName ckey f))
    (fun z => Ckeys.image (tokenName ckey (labs z)))
    live (fun _ hz => pastImage pastC hz) (fun z hz => ⟨cSize z hz, away z hz⟩)

/-- Role 3: First-slot marker (`t = j`) excludes `firstExcluded` of centers/survivors
and earlier first-slot markers. -/
def firstMarkerRoleExclusion {S : Finset ι} {rank : ι → ℕ} {labs : Ω → ι → Λ}
    {y : ι} {f : ι → Λ} {a s cCard e : ℕ}
    (Ckeys Ekeys : Finset τ) (ckey ekey : τ → Λ ⊕ ι) (P : Finset ι)
    (pastC : PastKeys S rank y Ckeys ckey)
    (pastE : PastKeys S rank y Ekeys ekey)
    (pastP : ∀ x ∈ P, x ∈ S ∧ rank x < rank y)
    (live : ∃ z, agrees S rank y f (labs z))
    (bound : ∀ z, agrees S rank y f (labs z) →
      let C := Ckeys.image (tokenName ckey (labs z))
      let Ex := Ekeys.image (tokenName ekey (labs z))
      let E := firstExcluded a s C Ex (P.image (labs z))
      (if s ≤ a + 10 then cCard else cCard - e) + P.card ≤ E.card ∧ labs z y ∉ E) :
    RoleExclusion S rank labs y f ((if s ≤ a + 10 then cCard else cCard - e) + P.card) := by
  let E := firstExcluded a s (Ckeys.image (tokenName ckey f))
    (Ekeys.image (tokenName ekey f)) (P.image f)
  let E_ext := fun z => firstExcluded a s (Ckeys.image (tokenName ckey (labs z)))
    (Ekeys.image (tokenName ekey (labs z))) (P.image (labs z))
  refine roleExclusionOfExt E E_ext live ?_ bound
  intro z hz
  have hC := pastImage pastC hz
  have hE := pastImage pastE hz
  have hP : P.image f = P.image (labs z) :=
    Finset.image_congr fun x hx => hz x (pastP x hx).1 (pastP x hx).2
  simp only [E, E_ext, firstExcluded, hC, hE, hP]

/-- Role 4: Post-first request (`t > j`) excludes the block-end center set `C_f(4*(t/4)+4)`,
whose birth contacts strictly precede `y` in `ordinal` via `endKeys`. -/
def postFirstRoleExclusion {S : Finset ι} {labs : Ω → ι → Λ}
    {y : ι} {f : ι → Λ} {j N t cCard : ℕ}
    (r : ι → Record Λ) (tie : ι → ℕ)
    (bound : ∀ x ∈ S, tie x < N)
    (site : (r y).slot = some t) (late : j < t) (start : t ≤ (r y).date)
    (Ckeys : Finset τ) (ckey : τ → Λ ⊕ ι)
    (born : ∀ p ∈ Ckeys, ∀ x, ckey p = Sum.inr x →
      x ∈ S ∧ (r x).slot = none ∧ (r x).date < 4 * (t / 4) + 4)
    (live : ∃ z, agrees S (fun x => ordinal j N (r x) (tie x)) y f (labs z))
    (cSize : ∀ z, agrees S (fun x => ordinal j N (r x) (tie x)) y f (labs z) →
      cCard ≤ (Ckeys.image (tokenName ckey (labs z))).card)
    (away : ∀ z, agrees S (fun x => ordinal j N (r x) (tie x)) y f (labs z) →
      labs z y ∉ Ckeys.image (tokenName ckey (labs z))) :
    RoleExclusion S (fun x => ordinal j N (r x) (tie x)) labs y f cCard := by
  have pastC := endKeys r tie j N t bound site late start born
  exact roleExclusionOfExt (Ckeys.image (tokenName ckey f))
    (fun z => Ckeys.image (tokenName ckey (labs z)))
    live (fun _ hz => pastImage pastC hz) (fun z hz => ⟨cSize z hz, away z hz⟩)

/-- Role 5: Guard request at date 44 requires zero exclusions (`E = ∅`). -/
def guardRoleExclusion {S : Finset ι} {rank : ι → ℕ} {labs : Ω → ι → Λ}
    {y : ι} {f : ι → Λ} :
    RoleExclusion S rank labs y f 0 where
  E := ∅
  enough := Nat.zero_le _
  avoid _ _ := notMem_empty _

#print axioms roleExclusionOfKeys
#print axioms roleExclusionOfExt
#print axioms extraRoleExclusion
#print axioms preFirstRoleExclusion
#print axioms firstMarkerRoleExclusion
#print axioms postFirstRoleExclusion
#print axioms guardRoleExclusion
end
end Short2755.Primary.RootGame.Alias29.Contacts.BandOrder
