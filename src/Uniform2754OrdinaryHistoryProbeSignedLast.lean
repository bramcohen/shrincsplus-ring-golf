import Uniform2754OrdinaryHistoryDrawPrecise
import Uniform2754OrdinaryHistoryProbeSignedMix
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

section
section
section
section
section
namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

variable {J X : Type} [Fintype J] [DecidableEq J] {w : Path} {p : X → Path}
    (j0 : J) (v : J → ℚ)
def weights (a : Account p w) : ℚ × ℚ := (a.M-12*a.A true,a.A true)
def homogeneous (w : Path) : Leaf w J → ℚ := Signed.tag none j0 v (model (entire w) 2048)
def delta (w : Path) : Leaf w J → ℚ := Signed.adjust (none,j0) (homogeneous j0 v w) (-2036,2048)

theorem adjustPrice (a : Account p w) :
    a.price j0 v = Signed.adjust (none,j0) (delta j0 v w) (weights a) := by
  funext x
  rcases x with ⟨_|x,j⟩
  · by_cases e : j=j0
    · subst j
      simp only [Account.price,Signed.tag,table,Signed.signed,model,Signed.conditional,
        Signed.adjust,delta,homogeneous,weights,if_true]
      ring
    simp [Account.price,Signed.tag,table,Signed.signed,model,Signed.conditional,
      Signed.adjust,delta,homogeneous,weights,e]
  simp [Account.price,Signed.tag,table,Signed.signed,model,Signed.conditional,
    Signed.adjust,delta,homogeneous,weights]
  ring

variable {B : Type} [DecidableEq B] (hit : Leaf w J → Finset B)
def moment (S : Finset B) (i : ℕ) :=
  Signed.eval hit (List.replicate i (homogeneous j0 v w)) S
def diff (f : ℕ → ℚ) (i : ℕ) := Signed.mix (List.replicate i (-2036,2048)) f 0

theorem transform (dark : hit (none,j0)=∅) (S : Finset B) (L : List (Account p w)) :
    Signed.eval hit (L.map (Account.price j0 v)) S =
      Signed.mix (L.map weights) (diff (moment j0 v hit S)) 0 := by
  have price : L.map (Account.price j0 v) =
      (L.map weights).map (Signed.adjust (none,j0) (delta j0 v w)) := by
    rw [List.map_map]
    exact List.map_congr_left fun a _ => adjustPrice j0 v a
  have h (i : ℕ) : Signed.eval hit (List.replicate i (delta j0 v w)) S =
      diff (moment j0 v hit S) i := by
    have eq := Signed.collect hit (none,j0) dark (homogeneous j0 v w)
        (List.replicate i (-2036,2048)) S
    rw [List.map_replicate] at eq
    exact eq
  rw [price,Signed.collect hit (none,j0) dark]
  simp_rw [h]
end Seam
end

namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

variable {T : Type} [Fintype T]
theorem mixSum (L : List (ℚ × ℚ)) (m : T → ℚ) (f : T → ℕ → ℚ) (i : ℕ) :
    (∑ t,m t * Signed.mix L (f t) i) =
    Signed.mix L (fun j => ∑ t,m t * f t j) i := by
  induction L generalizing i with
  | nil => rfl
  | cons a L ih =>
    simp only [Signed.mix,mul_add,sum_add_distrib]
    rw [←ih,←ih,mul_sum,mul_sum]
    congr 1 <;> apply sum_congr rfl <;> intro t _ <;> ring

theorem avgDiff (L : List (ℚ × ℚ)) (m : T → ℚ) (f : T → ℕ → ℚ) :
    (∑ t,m t * Signed.mix L (diff (f t)) 0) =
    Signed.mix L (diff (fun j => ∑ t,m t * f t j)) 0 := by
  rw [mixSum L m (fun t => diff (f t))]
  congr 1
  funext i
  exact mixSum (List.replicate i (-2036,2048)) m f 0

theorem averagePrice (L : List (ℚ × ℚ)) (low : ∀ a ∈ L,0 ≤ a.1 ∧ 0 ≤ a.2)
    (m : T → ℚ) (pos : ∀ t,0 ≤ m t)
    (cost : T → ℚ) (f : T → ℕ → ℚ)
    (row : ∀ t,cost t ≤ Signed.mix L (diff (f t)) 0)
    (upper : ℕ → ℚ)
    (cap : ∀ j, j ≤ L.length → diff (fun i => ∑ t,m t*f t i) j ≤ upper j) :
    (∑ t,m t * cost t) ≤ Signed.mix L upper 0 := by
  refine le_trans (sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (row t) (pos t)) ?_
  rw [avgDiff]
  exact Signed.mixLe L low _ (fun j _ h => cap j (by simpa using h))

end Seam
end

namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

variable {J X : Type} [Fintype J] [DecidableEq J] {w : Path} {p : X → Path}
    (j0 : J) (v : J → ℚ)
theorem tagApply (tot : ∑ j,v j=1) (f : Leaf w J → ℚ) (dark : ∀ j,f (none,j)=f (none,j0))
    (a : Account p w) :
    (∑ x,a.source j0 v x * f x) =
    ∑ x,frequency (entire w) p a.pool x * (∑ j,v j * f (x,j)) := by
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  cases x with
  | none =>
    simp only [Account.source,Signed.tag,Signed.conditional,if_true,dark,←sum_mul,tot,one_mul]
    simp
  | some r =>
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    simp [Account.source,Signed.tag,Signed.conditional,mul_assoc]

theorem frequencyApply (g : Report (entire w) → ℚ) (U : Finset X) :
    (∑ x,frequency (entire w) p U x * g x) =
    ∑ z ∈ U ×ˢ (univ : Finset PhysicalRanks.Column),
      g (report (entire w) (p z.1) z.2)/1020 := by
  simp only [frequency,←sum_boole,sum_div,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  rw [sum_eq_single (report (entire w) (p z.1) z.2)]
  · simp;ring
  · intro x _ hx
    simp [Ne.symm hx]
  simp

theorem sourceEval (tot : ∑ j,v j=1) (f : Leaf w J → ℚ) (dark : ∀ j,f (none,j)=f (none,j0))
    (a : Account p w) :
    (∑ x,a.source j0 v x * f x) =
    ∑ z ∈ a.pool ×ˢ (univ : Finset PhysicalRanks.Column),
      (∑ j,v j * f (report (entire w) (p z.1) z.2,j))/1020 :=
  (tagApply j0 v tot f dark a).trans (frequencyApply _ _)
end Seam
end

namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

local instance : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {J X : Type} [Fintype J] [DecidableEq J] {w : Path} {p : X → Path}
    (j0 : J) (v : J → ℚ) (r : Ranks J) (S : Finset Probe)

def fired (w : Path) (a : Path) (c : PhysicalRanks.Column) (j : J) :=
  S.filter fun q => serves w r (completePath a c) c j q

theorem firedEq {a : Path} {c : PhysicalRanks.Column} (j : J)
    (miss : a.site 36 ≠ w.site 36) :
    fired r S w a c j = recorded w r S (report (entire w) a c,j) := by
  have start : (completePath a c).site 36 ≠ w.site 36 := by
    rw [unchangedSite _ _ (by decide : 36≤44)];exact miss
  ext q
  by_cases need : q ∈ S
  · rw [exactRecord start need]
    simp [fired,need]
  simp [fired,recorded,need]

def realPrice : List (Account p w) → Finset Probe → ℚ
  | [],U => if U=∅ then 1 else 0
  | a::L,U =>
    ∑ z ∈ a.pool ×ˢ (univ : Finset PhysicalRanks.Column),
      (∑ j,v j * realPrice L (U \ fired r S w (p z.1) z.2 j))/1020

theorem actualEval (tot : ∑ j,v j=1) (L : List (Account p w)) (U : Finset Probe) :
    realPrice v r S L U = Signed.eval (recorded w r S) (L.map (Account.source j0 v)) U := by
  induction L generalizing U with
  | nil => rfl
  | cons a L ih =>
    let g := fun x => Signed.eval (recorded w r S) (L.map (Account.source j0 v))
      (U \ recorded w r S x)
    have dark (j : J) : g (none,j)=g (none,j0) := by
      have f (i : J) : recorded w r S (none,i) = ∅ :=
        subset_empty.mp ((recordsIn w r S none i).trans (scope (recordsFit w S)).dark.le)
      simp [g,f]
    rw [realPrice,List.map_cons,Signed.eval,sourceEval j0 v tot g dark a]
    apply sum_congr rfl
    intro z hz
    have miss : (p z.1).site 36 ≠ w.site 36 :=
      fun e => Bool.noConfusion ((a.law.base.start _ (mem_product.mp hz).1).mp e)
    simp only [g,firedEq r S _ miss,ih]
end Seam
end

namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

local instance : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {J X : Type} [Fintype J] [DecidableEq J] {w : Path} {p : X → Path}
    (j0 : J) (v : J → ℚ) (r : Ranks J) (S : Finset Probe)

theorem invoice (tot : ∑ j,v j=1) (low : ∀ j,0 ≤ v j)
    (L : List (Account p w)) (bound : reserved L)
    (special : Account p w) (U : Finset Probe) :
    realPrice v r S (special::L) U ≤
    Signed.mix ((special::L).map weights)
      (diff (moment j0 v (recorded w r S) U)) 0 := by
  have dark : recorded w r S (none,j0) = ∅ :=
    subset_empty.mp ((recordsIn w r S none j0).trans (scope (recordsFit w S)).dark.le)
  rw [actualEval j0 v r S tot,←transform j0 v (recorded w r S) dark U (special::L)]
  exact terminalCharge w r S j0 v tot low L bound special U

variable {T : Type} [Fintype T]
theorem pooledInvoice (tot : ∑ j,v j=1) (low : ∀ j,0 ≤ v j)
    (m : T → ℚ) (pos : ∀ t,0 ≤ m t)
    (target : T → Path) (ranks : T → Ranks J)
    (L : ∀ t,List (Account p (target t))) (bound : ∀ t,reserved (L t))
    (special : ∀ t,Account p (target t)) (U : T → Finset Probe)
    (A : List (ℚ × ℚ)) (commonRates : ∀ t,(special t :: L t).map weights=A)
    (rates : ∀ a ∈ A,0 ≤ a.1 ∧ 0 ≤ a.2)
    (upper : ℕ → ℚ)
    (cap : ∀ j, j ≤ A.length → diff (fun i => ∑ t,m t *
      moment j0 v (recorded (target t) (ranks t) S) (U t) i) j ≤ upper j) :
    (∑ t,m t * realPrice v (ranks t) S (special t :: L t) (U t)) ≤ Signed.mix A upper 0 := by
  apply averagePrice A rates m pos _ (fun t => moment j0 v
      (recorded (target t) (ranks t) S) (U t)) _ upper cap
  intro t
  rw [←commonRates t]
  exact invoice j0 v (ranks t) S tot low (L t) (bound t) (special t) (U t)
end Seam
end

namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

open Reentry.Partial.Flex.Wide.History2754

def Qualified {X : Type} (p : X → Path) (w : Path) (U : Finset X)
    (s : Status) (A : Bool → ℚ) : Prop :=
  if s.live then (∀ x ∈ U,(p x).site 36=w.site 36) ∧ Reentry.Sparse p blank U 36 (A false)
  else Law p w U A

theorem qualified {X : Type} {p : X → Path} {w : Path} {U : Finset X}
    {u : ℕ} {key : X → Fin u} {v : Status} {M : ℚ}
    (hu : Width u) (hw : (w.site 0).val < u) (old : Paired.History p key w U 9 M v) :
    Qualified p w U (Reentry.Partial.Flex.normalize v) (basicWeight v M) := by
  rw [Qualified,normalLive]
  cases v with
  | pending => exact basicLaw hu hw old rfl
  | released => exact basicLaw hu hw old rfl
  | centered => exact ⟨fun x hx => (old.1 x hx).mpr rfl,old.2⟩

variable {H X : Type} [Fintype H] [DecidableEq H] [DecidableEq X] {q z : ℕ}
    {r : H → Choice} {b : H → Run} {w : Path} {m : Paired.Mask} {d : Fin 4}
    {Z : H → Finset X} {P : Finset (H → X)} {p : X → Path}

variable {u : ℕ} {key : X → Fin u} {S V L : H → Finset X}
    {g : H → Status} {M A N : H → ℚ}


section
variable {D R K : Finset X} {v : Status} {a z₈ : ℚ} {l : Run}
omit [DecidableEq X] in
theorem lastLaw (hu : Width u) (hw : (w.site 0).val < u)
    (old : Paired.History p key w D 8 a v) (s : R ⊆ D) (ne : R.Nonempty) (sub : K ⊆ R)
    (model : ∀ x ∈ R,Models (p x) w 32 l)
    (next : Paired.History p key w R 9 z₈ (v.after 8 (.plain l) true))
    (o : Option Wide.Ticket) (dark : ∀ t,o=some t → l=.dark)
    (hit : ∀ t,o=some t → ∀ x ∈ K,t.keeps 32 (p x) w) :
    Qualified p w K (Wide.pairStatus (v.after 8 (.plain l) true) none o)
      (fun e => z₈ * pairRate (v.after 8 (.plain l) true) u none o e) := by
  cases o with
  | none =>
    simp only [pairRate,Wide.pairStatus,Wide.nameAfter,←Wide.normalScale]
    exact qualified hu hw (Wide.smaller next sub)
  | some t =>
    obtain rfl := dark t rfl
    change Paired.History p key w R 9 z₈ v at next
    have before := darkOld old s ne model next
    have n := (Nat.cast_nonneg _).trans (Paired.totalHistory hu hw before)
    have h := t.load hw before (by decide) le_rfl n sub (hit t rfl)
    change Law p w K (fun y =>
      z₈ * Reentry.Partial.Flex.Wide.History2754.Witness.Repeated.fee (32+t.d.val) t.j (options 8 t.j t.n) (t.rate u 8 v) y)
    simp only [←scaleFee]
    exact feeLaw (fromClub h) (by omega) (Reentry.Partial.Flex.Wide.History2754.Witness.Repeated.reaches (hit t rfl))
end


end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
