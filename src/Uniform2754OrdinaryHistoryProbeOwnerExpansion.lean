import Uniform2754OrdinaryHistoryProbeSeamScore
import Uniform2754OrdinaryHistoryProbePoolPrior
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
section
section
section
section
section
namespace Seam.Pool
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling

open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired
open Reentry.Partial.Flex.Wide.History2754
variable {H X : Type} [Fintype H] [DecidableEq H] [DecidableEq X] {q z : ℕ}
    {r : H → Choice} {b : H → Run} {w : Path} {m : Paired.Mask} {d : Fin 4}
    {Z : H → Finset X} {P : Finset (H → X)} {p : X → Path}

variable {u : ℕ} {key : X → Fin u} {S V L : H → Finset X}
    {g : H → Status} {M A N : H → ℚ}


omit [Fintype H] [DecidableEq X] in
theorem allOwners (v0 : Vector11) (hu : Width u) (hw : (w.site 0).val < u)
    (old : ∀ j,Paired.History p key w (S j) 7 (M j) (g j))
    (sv : ∀ j,V j ⊆ S j) (_nv : ∀ j,(V j).Nonempty)
    (sz : ∀ j,Z j ⊆ V j) (nz : ∀ j,(Z j).Nonempty) (sl : ∀ j,L j ⊆ Z j)
    (mv : ∀ j,∀ y ∈ V j,Choice.Matches (p y) w 28 (r j))
    (mz : ∀ j,∀ y ∈ Z j,Models (p y) w 32 (b j))
    (mid : ∀ j,Paired.History p key w (V j) 8 (A j) (afterwards 7 g defer r j))
    (next : ∀ j,Paired.History p key w (Z j) 9 (N j)
      (Wide.plainAfter (afterwards 7 g defer r) 8 b (fun _ => true) j))
    (U : Finset H) (B : H → Option Wide.Ticket → Bool → ℚ)
    (selected : ∀ j ∈ U,∀ o : Option Wide.Ticket,(∀ t,o=some t → b j=.dark) →
      ∀ D ⊆ L j,(∀ t,o=some t → ∀ a ∈ D,t.keeps 32 (p a) w) →
      ∀ t, Law p (target (futureTargets w v0) t) D (fun y => N j * B j o y))
    (i e : Reentry.Partial.Flex.Wide.History2754.Plan H) (di : ∀ j t,i j=some t → Witness.block U r j=.plain .dark ∧ b j=.dark)
    (de : ∀ j t,e j=some t → b j=.dark) (j : H) :
    let v := Wide.plainAfter (afterwards 7 g defer r) 8 b (fun _ => true)
    ∀ t, Qualified p (target (futureTargets w v0) t) (Wide.pairBox p L (target (futureTargets w v0) t) (i,e) j) (names U v (i,e) j)
      (fun y => N j * preciseRates U v u B (i,e) j y) := by
  intro v t
  refine ticketOwner (w:=target (futureTargets w v0) t) hu ?_
    (fun j => priorHistory v0 t (by decide : 7 ≤ 9) (old j)) sv _nv sz nz sl
    (fun j y hy => priorChoice v0 t (mv j y hy))
    (fun j y hy => priorModels v0 t le_rfl (mz j y hy))
    (fun j => priorHistory v0 t (by decide : 8 ≤ 9) (mid j))
    (fun j => priorHistory v0 t le_rfl (next j)) U B ?_ i e di de j
  · rw [targetSite v0 t w 0 (by decide)]
    exact hw
  intro k hk o dark D sub kept
  exact selected k hk o dark D sub
    (fun d hd x hx => (futureKeeps w v0 t 32 le_rfl (p x) d).mp (kept d hd x hx)) t

end Seam.Pool
end

namespace Seam.Pool
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling


open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired
open Reentry.Partial.Flex.Wide.History2754
variable {X : Type} {p : X → Path} {w : Path} {s : Status} {u : ℕ} {key : X → Fin u}
    {T Z D : Finset X} {M N : ℚ} {B : Option Wide.Ticket → Bool → ℚ}

def SelectedGroup (p : X → Path) (w : Path) (T : Finset X) (u : ℕ) (s : Status) (M N : ℚ)
    (B : Option Wide.Ticket → Bool → ℚ) :=
  ∃ d : Fin 4, ((∀ a ∈ T,markAt (p a) w (28+d.val) 0 0) ∧
      ∀ o y,N * B o y = M * rootRate u s d o y) ∨
    (∃ far n,(∀ a ∈ T,scoreHit (p a) w d far n) ∧
      ∀ o y,N * B o y = M * scoreRate u s d far n o y)

theorem selectedGroup (hu : Width u) (hw : (w.site 0).val < u)
    (old : Paired.History p key w Z 7 M s) (sub : T ⊆ Z)
    (group : SelectedGroup p w T u s M N B)
    (o : Option Wide.Ticket) (hs : D ⊆ T) (hit : ∀ t,o=some t → ∀ a ∈ D,t.keeps 32 (p a) w)
    (v0 : Vector11) (t : SampleIndex) :
    Law p (target (futureTargets w v0) t) D (fun y => N * B o y) := by
  have width : ((target (futureTargets w v0) t).site 0).val < u := by
    rw [targetSite v0 t w _ (by decide)];exact hw
  have h := priorHistory v0 t (by decide : 7 ≤ 9) old
  have pay : ∀ g,o=some g → ∀ a ∈ D,g.keeps 32 (p a) (target (futureTargets w v0) t) :=
    fun g hg a ha => (futureKeeps w v0 t 32 le_rfl (p a) g).mpr (hit g hg a ha)
  obtain ⟨d,group⟩ := group
  have f : Reentry.Partial.frame (target (futureTargets w v0) t) (28+d.val) =
      Reentry.Partial.frame w (28+d.val) := by
    rw [Reentry.Partial.frame,Reentry.Partial.frame,Sibling,Sibling,
       targetSite v0 t w _ (by omega),targetDir v0 t w _ (by omega)]
  rcases group with ⟨g,c⟩|⟨far,n,g,c⟩
  · simp only [c]
    apply lawRoot hu width h (hs.trans sub) _ o pay
    intro a ha
    simpa only [markAt,f] using g a (hs ha)
  simp only [c]
  apply lawScore hu width h (hs.trans sub) _ o pay
  intro a ha
  simpa only [scoreHit,Full2754.Positive.stripHit,markAt,f] using g a (hs ha)

end Seam.Pool
end

namespace Seam.Pool
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling

open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired
open Reentry.Partial.Flex.Wide.History2754
variable {H X : Type} [Fintype H] [DecidableEq H] [DecidableEq X] {q z : ℕ}
    {r : H → Choice} {b : H → Run} {w : Path} {m : Paired.Mask} {d : Fin 4}
    {Z : H → Finset X} {P : Finset (H → X)} {p : X → Path}

variable {u : ℕ} {key : X → Fin u} {S V L : H → Finset X}
    {g : H → Status} {M A N : H → ℚ}


omit [Fintype H] [DecidableEq X] in
theorem markedOwners (v0 : Vector11) (hu : Width u) (hw : (w.site 0).val < u)
    (old : ∀ j,Paired.History p key w (S j) 7 (M j) (g j))
    (sv : ∀ j,V j ⊆ S j) (_nv : ∀ j,(V j).Nonempty)
    (sz : ∀ j,Z j ⊆ V j) (nz : ∀ j,(Z j).Nonempty) (sl : ∀ j,L j ⊆ Z j)
    (mv : ∀ j,∀ y ∈ V j,Choice.Matches (p y) w 28 (r j))
    (mz : ∀ j,∀ y ∈ Z j,Models (p y) w 32 (b j))
    (mid : ∀ j,Paired.History p key w (V j) 8 (A j) (afterwards 7 g defer r j))
    (next : ∀ j,Paired.History p key w (Z j) 9 (N j)
      (Wide.plainAfter (afterwards 7 g defer r) 8 b (fun _ => true) j))
    (U : Finset H) (B : H → Option Wide.Ticket → Bool → ℚ)
    (selected : ∀ j ∈ U,SelectedGroup p w (L j) u (g j) (M j) (N j) (B j))
    (i e : Reentry.Partial.Flex.Wide.History2754.Plan H) (di : ∀ j t,i j=some t → Witness.block U r j=.plain .dark ∧ b j=.dark)
    (de : ∀ j t,e j=some t → b j=.dark) (j : H) :
    let v := Wide.plainAfter (afterwards 7 g defer r) 8 b (fun _ => true)
    ∀ t, Qualified p (target (futureTargets w v0) t) (Wide.pairBox p L (target (futureTargets w v0) t) (i,e) j) (names U v (i,e) j)
      (fun y => N j * preciseRates U v u B (i,e) j y) := by
  exact allOwners v0 hu hw old sv _nv sz nz sl mv mz mid next U B
    (fun j hj o _ _ hs hit => selectedGroup hu hw (old j) ((sl j).trans ((sz j).trans (sv j)))
      (selected j hj) o hs hit v0) i e di de j

omit [Fintype H] [DecidableEq X] in
def BidRow.owner {I : Type} (v0 : Vector11) (hu : Width u) (hw : (w.site 0).val < u)
    (old : ∀ j,Paired.History p key w (S j) 7 (M j) (g j))
    (sv : ∀ j,V j ⊆ S j) (_nv : ∀ j,(V j).Nonempty)
    (sz : ∀ j,Z j ⊆ V j) (nz : ∀ j,(Z j).Nonempty) (sl : ∀ j,L j ⊆ Z j)
    (mv : ∀ j,∀ y ∈ V j,Choice.Matches (p y) w 28 (r j))
    (mz : ∀ j,∀ y ∈ Z j,Models (p y) w 32 (b j))
    (mid : ∀ j,Paired.History p key w (V j) 8 (A j) (afterwards 7 g defer r j))
    (next : ∀ j,Paired.History p key w (Z j) 9 (N j)
      (Wide.plainAfter (afterwards 7 g defer r) 8 b (fun _ => true) j))
    (U : Finset H) (B : H → Option Wide.Ticket → Bool → ℚ)
    (selected : ∀ j ∈ U,SelectedGroup p w (L j) u (g j) (M j) (N j) (B j))
    (o : I → Wide.Bids H)
    (di : ∀ x j t,(o x).1 j=some t → Witness.block U r j=.plain .dark ∧ b j=.dark)
    (de : ∀ x j t,(o x).2 j=some t → b j=.dark) (j : H)
    (T : Finset I) (pay : I → ℚ) (low : ∀ x ∈ T,0 ≤ pay x)
    (mass : I → ℚ)
    (away : ∀ x,let v := Wide.plainAfter (afterwards 7 g defer r) 8 b (fun _ => true)
      (names U v (o x) j).live=false)
    (major : ∀ x,let v := Wide.plainAfter (afterwards 7 g defer r) 8 b (fun _ => true)
      N j * preciseRates U v u B (o x) j false ≤ mass x) :
    BidRow I p w v0 :=
  let v := Wide.plainAfter (afterwards 7 g defer r) 8 b (fun _ => true)
  BidRow.ofBox L o j T pay low (fun x y => N j * preciseRates U v u B (o x) j y)
    (fun x => names U v (o x) j) away
    (fun t x => markedOwners v0 hu hw old sv _nv sz nz sl mv mz mid next U B selected
      (o x).1 (o x).2 (di x) (de x) j t) mass major

end Seam.Pool
end

namespace Seam.Pool
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling


namespace BidRow
variable {X I : Type} {p : X → Path} {w : Path} {q : Vector11}

def paid (a : BidRow I p w q) := ∑ i ∈ a.choices,a.pay i
def bump (a : BidRow I p w q) (k : ℚ) : BidRow I p w q :=
  { a with
    mass := fun i => a.mass i + max 0 (k*a.b-a.M) / a.paid
    major := fun i => (a.major i).trans (le_add_of_nonneg_right
      (div_nonneg (le_max_left _ _) (sum_nonneg a.low))) }

theorem bumpMass (a : BidRow I p w q) (k : ℚ) :
    (a.bump k).M=max a.M (k*a.b) := by
  have more : (a.bump k).M = a.M + a.paid*(max 0 (k*a.b-a.M)/a.paid) := by
    simp only [M,bump,mul_add,sum_add_distrib,paid,sum_mul]
  rw [more]
  by_cases h : a.paid=0
  · have e : ∀ i ∈ a.choices,a.pay i=0 := (sum_eq_zero_iff_of_nonneg a.low).mp h
    have em : a.M=0 := sum_eq_zero fun i hi => by rw [e i hi,zero_mul]
    have eb : a.b=0 := sum_eq_zero fun i hi => by rw [e i hi,zero_mul]
    simp [em,eb,h]
  rw [mul_div_cancel₀ _ h]
  rcases le_total (k*a.b) a.M with l|l
  · rw [max_eq_left l,max_eq_left (sub_nonpos.mpr l),add_zero]
  rw [max_eq_right l,max_eq_right (sub_nonneg.mpr l),add_comm,sub_add_cancel]

theorem bumpB (a : BidRow I p w q) (k : ℚ) : (a.bump k).b=a.b := rfl

def prepare : List (BidRow I p w q) → List (BidRow I p w q)
  | [] => []
  | a::L => a.bump (32+6*((L.length+1:ℕ):ℚ)) :: prepare L

theorem count (L : List (BidRow I p w q)) : (prepare L).length=L.length := by
  induction L with
  | nil => rfl
  | cons a L ih => simp only [prepare,List.length_cons,ih]

theorem prepared (L : List (BidRow I p w q)) : restReady (prepare L) := by
  induction L with
  | nil => trivial
  | cons a L ih =>
    rw [prepare,restReady,count,bumpB,bumpMass]
    exact ⟨le_max_right _ _,ih⟩

end BidRow
end Seam.Pool
end

namespace Seam.Pool
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling


namespace BidRow
variable {X I N : Type} {p : X → Path} {w : Path} {q : Vector11}

theorem bLow (a : BidRow I p w q) : 0 ≤ a.b := by
  let t : SampleIndex := ⟨⟨[false,false,false,false],(memWords _ _).mpr rfl⟩,
    ⟨[false,false,false,false],(memWords _ _).mpr rfl⟩,(false,false,⟨0,⟨0,by decide⟩⟩),0,0⟩
  exact (a.asBlend t).positive

theorem enough (L : List (BidRow I p w q)) (h : restReady L) :
    ∀ a ∈ L,12*a.b ≤ a.M := by
  induction L with
  | nil => simp
  | cons a L ih =>
    intro g hg
    rcases List.mem_cons.mp hg with eq|e
    · subst g
      have l : (12:ℚ) ≤ 32+6*((L.length+1:ℕ):ℚ) := by
        linarith [Nat.cast_nonneg (α:=ℚ) (L.length+1)]
      exact (mul_le_mul_of_nonneg_right l (bLow a)).trans h.1
    exact ih h.2 g e

def reserve (a : BidRow I p w q) (L : List (BidRow I p w q)) := a.bump 12 :: prepare L

theorem untouched (v : Vector11 → ℚ) (L : List (BidRow I p w q))
    (f : List (Blend.Draw X Vector11) → ℚ) : draws v (prepare L) f=draws v L f := by
  induction L generalizing f with
  | nil => rfl
  | cons a L ih => simp only [prepare,draws,ih];rfl

theorem samePrice (v : Vector11 → ℚ) (a : BidRow I p w q) (L : List (BidRow I p w q))
    (f : List (Blend.Draw X Vector11) → ℚ) : draws v (reserve a L) f=draws v (a::L) f := by
  simp only [reserve,draws,untouched]
  rfl

theorem dynamic [Fintype N] [DecidableEq N] (v : Vector11 → ℚ)
    (tot : ∑ j,v j=1) (low : ∀ j,0 ≤ v j)
    (left : ∀ j a,v (Function.update j 9 a)=v j)
    (right : ∀ j a,v (Function.update j 10 a)=v j)
    (C : N → Center.Row p w) (a : BidRow I p w q)
    (L : List (BidRow I p w q))
    (size : Fintype.card N + (a::L).length ≤ 78) :
    (∑ z : SampleIndex × (N → Rim.Draw Vector11), (scale 0 * Rim.drawMass v z.2) *
      ∑ x ∈ Center.pool C,draws v (a::L)
        (fun y => if Center.suffix (routed (futureRouting q) z.1)
          (fun u => (z.2 u).1) (fun u => (z.2 u).2)
          p (target (futureTargets w q) z.1) x y then 1 else 0)) ≤
      (∏ i,(C i).M) * Signed.mix (((reserve a L).map fees).map unspent)
        (positiveParts 0 (RimArithmetic.transfer (Fintype.card N))) 0 := by
  have cost : ∀ g ∈ reserve a L,12*g.b ≤ g.M := by
    intro g hg
    rcases List.mem_cons.mp hg with rfl|e
    · rw [bumpB,bumpMass];exact le_max_right _ _
    exact enough _ (prepared L) g e
  have z := charge v tot low left right C (a.bump 12) (prepare L) (prepared L) cost
    (by rw [List.length_cons,count]; exact size)
  simp_rw [←samePrice v a L]
  exact z

end BidRow
end Seam.Pool
end

namespace Seam.Pool
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling


namespace BidRow
variable {X I N : Type} {p : X → Path} {w : Path} {q : Vector11}

def receiptRest : List (BidRow I p w q) → List (ℚ × ℚ)
  | [] => []
  | a::L => (max a.M ((32+6*((L.length+1:ℕ):ℚ))*a.b),a.b) :: receiptRest L

def receipt (a : BidRow I p w q) (L : List (BidRow I p w q)) :=
  (max a.M (12*a.b),a.b) :: receiptRest L

theorem exposed (a : BidRow I p w q) (k : ℚ) :
    unspent (fees (a.bump k))=(max a.M (k*a.b),a.b) := by
  simp only [unspent,fees,bumpMass,bumpB,sub_add_cancel]

theorem recordedRest (L : List (BidRow I p w q)) :
    ((prepare L).map fees).map unspent = receiptRest L := by
  induction L with
  | nil => rfl
  | cons a L ih => rw [prepare,List.map_cons,List.map_cons,exposed,ih,receiptRest]

theorem recordedFees (a : BidRow I p w q) (L : List (BidRow I p w q)) :
    ((reserve a L).map fees).map unspent = receipt a L := by
  rw [reserve,List.map_cons,List.map_cons,exposed,recordedRest,receipt]

theorem price [Fintype N] [DecidableEq N] (v : Vector11 → ℚ)
    (tot : ∑ j,v j=1) (low : ∀ j,0 ≤ v j)
    (left : ∀ j a,v (Function.update j 9 a)=v j)
    (right : ∀ j a,v (Function.update j 10 a)=v j)
    (C : N → Center.Row p w) (a : BidRow I p w q)
    (L : List (BidRow I p w q))
    (size : Fintype.card N + (a::L).length ≤ 78) :
    (∑ z : SampleIndex × (N → Rim.Draw Vector11), (scale 0 * Rim.drawMass v z.2) *
      ∑ x ∈ Center.pool C,draws v (a::L)
        (fun y => if Center.suffix (routed (futureRouting q) z.1)
          (fun u => (z.2 u).1) (fun u => (z.2 u).2)
          p (target (futureTargets w q) z.1) x y then 1 else 0)) ≤
      (∏ i,(C i).M) * Signed.mix (receipt a L)
        (positiveParts 0 (RimArithmetic.transfer (Fintype.card N))) 0 := by
  rw [←recordedFees]
  exact dynamic v tot low left right C a L size

end BidRow
end Seam.Pool
end

namespace Seam.PhysicalSum
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired

variable {H K J : Type} {e : H → K} (onto : Function.Surjective e)
include onto

theorem transport (P : K → Prop) : (∃ i,P (e i)) ↔ ∃ j,P j := by
  refine ⟨fun ⟨i,h⟩ => ⟨e i,h⟩,?_⟩
  rintro ⟨j,h⟩
  obtain ⟨i,rfl⟩ := onto j
  exact ⟨i,h⟩

theorem joins (a : K → Path) (n t : ℕ) (x : Site) :
    Contacts.Joined (tapesOf (a ∘ e)) n t x ↔ Contacts.Joined (tapesOf a) n t x := by
  induction n generalizing t x with
  | zero =>
    rw [Contacts.Joined,Contacts.Joined]
    exact transport onto (fun j => (a j).site t=x)
  | succ n ih =>
    rw [Contacts.Joined,Contacts.Joined]
    apply forall_congr'
    intro b
    exact or_congr (ih _ _) (transport onto (fun j =>
      step ((a j).site t) (!(a j).dir t) = step x b))

theorem relabel (r : Ranks J) (a : K → Path) (c : K → PhysicalRanks.Column) (j : K → J) (w : Path) :
    terminal r (a ∘ e) (c ∘ e) (j ∘ e) w ↔ terminal r a c j w := by
  unfold terminal
  apply and_congr
  · apply forall_congr'
    intro t
    refine imp_congr_right fun _ => imp_congr_right fun _ => ?_
    unfold Contacts.Valid
    rw [joins onto]
    exact or_congr Iff.rfl (transport onto (fun i =>
      step ((a i).site t) (!(a i).dir t) = Sibling w t ∧ r.goal t ≤ r.helper (j i) t))
  unfold Guard
  exact and_congr
    (transport onto (fun i => GuardS (endAt (a i) (r.column (c i))) (endAt w r.last)))
    (and_congr
      (transport onto (fun i => GuardT (endAt (a i) (r.column (c i))) (endAt w r.last)))
      (or_congr
        (transport onto (fun i => GuardR (endAt (a i) (r.column (c i))) (endAt w r.last)))
        (forall_congr' fun v =>
          transport onto (fun i => GuardX (endAt (a i) (r.column (c i))) (endAt w r.last) v))))

end Seam.PhysicalSum
end

namespace Seam.PhysicalSum
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired

theorem axes {A : Type} {n : ℕ} (s : Fin (n+1) → Finset A)
    (f : (Fin (n+1) → A) → ℚ) :
    (∑ x ∈ Fintype.piFinset s,f x) =
      ∑ a ∈ s 0,∑ y ∈ Fintype.piFinset (fun i : Fin n => s i.succ),
        f (Fin.cons a y) := by
  let e := Fin.consEquiv (fun _ : Fin (n+1) => A)
  let m := s 0 ×ˢ Fintype.piFinset (fun i : Fin n => s i.succ)
  have valid (v : A × (Fin n → A)) : e v ∈ Fintype.piFinset s ↔ v ∈ m := by
    rw [Fintype.mem_piFinset,Fin.forall_fin_succ,mem_product,Fintype.mem_piFinset]
    simp only [e,Fin.consEquiv_apply,Fin.cons_zero,Fin.cons_succ]
  have same : Fintype.piFinset s = m.map e.toEmbedding := by
    ext x
    rw [mem_map]
    exact ⟨fun h => ⟨e.symm x,(valid _).mp (by simpa using h),e.apply_symm_apply x⟩,
      by rintro ⟨v,h,rfl⟩;exact (valid v).mpr h⟩
  rw [same,sum_map,sum_product] <;> rfl

theorem noAxes {A : Type} (s : Fin 0 → Finset A) :
    Fintype.piFinset s = {fun i => Fin.elim0 i} := by
  ext x
  rw [Fintype.mem_piFinset,mem_singleton]
  exact ⟨fun _ => funext fun i => Fin.elim0 i,fun _ i => Fin.elim0 i⟩

end Seam.PhysicalSum
end

namespace Seam.PhysicalSum
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired

open Pool Pool.BidRow
variable {N X I : Type} {p : X → Path} {w : Path} {q : Vector11} {n : ℕ}

abbrev Atom (I X : Type) := Σ _ : I,(X × PhysicalRanks.Column) × Vector11
def domain (a : BidRow I p w q) : Finset (Atom I X) :=
  a.choices.sigma fun i => (a.pool i ×ˢ univ) ×ˢ univ

def fee (v : Vector11 → ℚ) (a : BidRow I p w q) (z : Atom I X) :=
  a.pay z.1 * v z.2.2 / 1020
def read (z : Atom I X) : Blend.Draw X Vector11 := (z.2.1.1,z.2.1.2,z.2.2)

theorem drawCons (v : Vector11 → ℚ) (a : BidRow I p w q) (L : List (BidRow I p w q))
    (f : List (Blend.Draw X Vector11) → ℚ) :
    BidRow.draws v (a::L) f =
      ∑ z ∈ domain a,fee v a z * BidRow.draws v L (fun y => f (read z :: y)) := by
  rw [BidRow.draws,domain,sum_sigma]
  apply sum_congr rfl
  intro i _
  conv_rhs => rw [sum_product]
  rw [mul_sum]
  apply sum_congr rfl
  intro x _
  rw [sum_div,mul_sum]
  apply sum_congr rfl
  intro j _
  simp only [read,fee]
  ring

theorem productDraw (v : Vector11 → ℚ) (a : Fin n → BidRow I p w q)
    (f : List (Blend.Draw X Vector11) → ℚ) :
    BidRow.draws v (List.ofFn a) f =
      ∑ z ∈ Fintype.piFinset (fun k => domain (a k)),
      (∏ k,fee v (a k) (z k)) * f (List.ofFn (fun i => read (z i))) := by
  induction n generalizing f with
  | zero => rw [noAxes,sum_singleton];simp [BidRow.draws]
  | succ n ih =>
    rw [List.ofFn_succ,drawCons,axes]
    apply sum_congr rfl
    intro x _
    rw [ih,mul_sum]
    apply sum_congr rfl
    intro y _
    simp only [Fin.prod_univ_succ,List.ofFn_succ,Fin.cons_zero,Fin.cons_succ,mul_assoc]

end Seam.PhysicalSum
end

namespace Seam.PhysicalSum
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired

open Pool Pool.BidRow
variable {N X I : Type} {p : X → Path} {w : Path} {q : Vector11} {n : ℕ}

def labeled (r : Ranks Vector11) (c : N → PhysicalRanks.Column) (j : N → Vector11)
    (p : X → Path) (w : Path) (x : N → X) (y : Fin n → Blend.Draw X Vector11) :=
  terminal r
    (Sum.elim (fun i => completePath (p (x i)) (c i))
      (fun i => completePath (p (y i).1) (y i).2.1))
    (Sum.elim c (fun i => (y i).2.1))
    (Sum.elim j (fun i => (y i).2.2)) w

theorem exactSuffix (r : Ranks Vector11) (c : N → PhysicalRanks.Column) (j : N → Vector11)
    (p : X → Path) (w : Path) (x : N → X) (y : Fin n → Blend.Draw X Vector11) :
    Center.suffix r c j p w x (List.ofFn y) ↔ labeled r c j p w x y := by
  let R := {d : Blend.Draw X Vector11 // d ∈ List.ofFn y}
  let g : Fin n → R := fun k => ⟨y k,List.mem_ofFn.mpr ⟨k,rfl⟩⟩
  let e : N ⊕ Fin n → N ⊕ R := Sum.map id g
  have onto : Function.Surjective e := by
    rintro (i|⟨d,h⟩)
    · exact ⟨.inl i,rfl⟩
    obtain ⟨k,rfl⟩ := List.mem_ofFn.mp h
    exact ⟨.inr k,rfl⟩
  have lift {A : Type} (f : N → A) (h : Blend.Draw X Vector11 → A) :
      (Sum.elim f (fun d : R => h d.val)) ∘ e = Sum.elim f (fun k => h (y k)) := by
    funext a
    cases a <;> rfl
  have h := relabel onto r
    (Sum.elim (fun i => completePath (p (x i)) (c i))
      (fun d : R => completePath (p d.val.1) d.val.2.1))
    (Sum.elim c (fun d : R => d.val.2.1))
    (Sum.elim j (fun d : R => d.val.2.2)) w
  rw [lift _ (fun d => completePath (p d.1) d.2.1),
      lift _ (fun d => d.2.1),lift _ (fun d => d.2.2)] at h
  exact h.symm

end Seam.PhysicalSum
end

namespace Seam.PhysicalSum
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired

open Pool Pool.BidRow
variable {N X I : Type} {p : X → Path} {w : Path} {q : Vector11} {n : ℕ}

open Reentry.Uniform2754.HighSource.Rolling
variable [Fintype N] [DecidableEq N]

def direct (v : Vector11 → ℚ) (C : N → Center.Row p w) (a : Fin n → BidRow I p w q) :=
    ∑ z : SampleIndex × (N → Rim.Draw Vector11), (Pool.scale 0 * Rim.drawMass v z.2) *
      ∑ x ∈ Center.pool C,∑ y ∈ Fintype.piFinset (fun k => domain (a k)),
        (∏ k, PhysicalSum.fee v (a k) (y k)) *
        (if labeled (routed (futureRouting q) z.1)
          (fun u => (z.2 u).1) (fun u => (z.2 u).2)
          p (Pool.target (futureTargets w q) z.1) x (fun k => read (y k)) then (1:ℚ) else 0)

theorem expanded (v : Vector11 → ℚ)
    (tot : ∑ j,v j=1) (low : ∀ j,0 ≤ v j)
    (left : ∀ j a,v (Function.update j 9 a)=v j)
    (right : ∀ j a,v (Function.update j 10 a)=v j)
    (C : N → Center.Row p w) (a : Fin (n+1) → BidRow I p w q)
    (size : Fintype.card N + (n+1) ≤ 78) :
    direct v C a ≤ (∏ i,(C i).M) *
      Signed.mix (receipt (a 0) (List.ofFn fun i : Fin n => a i.succ))
        (positiveParts 0 (RimArithmetic.transfer (Fintype.card N))) 0 := by
  refine le_trans ?_ (BidRow.price v tot low left right C (a 0)
    (List.ofFn fun i : Fin n => a i.succ) (by simp only [List.length_cons,List.length_ofFn];exact size))
  unfold direct
  apply le_of_eq
  apply sum_congr rfl
  intro z _
  apply congrArg ((Pool.scale 0 * Rim.drawMass v z.2) * ·)
  apply sum_congr rfl
  intro x _
  rw [←List.ofFn_succ,productDraw]
  apply sum_congr rfl
  intro y _
  simp only [exactSuffix]

end Seam.PhysicalSum
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
