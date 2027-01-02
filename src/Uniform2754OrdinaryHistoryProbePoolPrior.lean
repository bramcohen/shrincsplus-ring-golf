import Uniform2754OrdinaryHistoryProbePoolPhysical
import Uniform2754OrdinaryHistoryProbeSignedOwner
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000
section
namespace Seam.Pool
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling


open Reentry.Partial Reentry.Partial.Flex Paired
variable {X H I : Type} {p : X → Path} {U : Finset X} {w : Path} {s : Status}
    {A : Bool → ℚ}

theorem futureKeeps (w : Path) (q : Vector11) (t : SampleIndex)
    (b : ℕ) (le : b ≤ 32) (a : Path) (u : Wide.Ticket) :
    u.keeps b a (target (futureTargets w q) t) ↔ u.keeps b a w := by
  have l : b+u.d.val < 36 := by omega
  have h : (target (futureTargets w q) t).dir (b+u.d.val)= w.dir (b+u.d.val) := by
    simp only [target,futureTargets,futurePath,if_pos l]
  have e : (target (futureTargets w q) t).site (b+u.d.val)= w.site (b+u.d.val) :=
    through36 w t.1 t.2.1 t.2.2.1.1 t.2.2.1.2.1 _ l.le
  simp only [Wide.Ticket.keeps,inGroup,Reentry.Partial.frame,Sibling,h,e]

theorem futureBox (w : Path) (q : Vector11) (t : SampleIndex)
    (Z : H → Finset X) (o : Wide.Bids H) (j : H) :
    Wide.pairBox p Z (target (futureTargets w q) t) o j = Wide.pairBox p Z w o j := by
  simp only [Wide.pairBox,futureKeeps w q t 28 (by decide),futureKeeps w q t 32 le_rfl]

def fromLive (h : Qualified p w U s A) (live : s.live=true) : Center.Row p w :=
  let e := (if_pos live).mp (show (if s.live then
    (∀ x ∈ U,(p x).site 36=w.site 36) ∧ Reentry.Sparse p blank U 36 (A false)
    else Law p w U A) from h)
  ⟨U,A false,e.1,e.2⟩

def fromAway (h : Qualified p w U s A) (away : s.live=false) (M : ℚ) (pad : A false ≤ M) :
    Account p w where
  pool := U
  A := A
  M := M
  law := by simpa only [Qualified,away,Bool.false_eq_true,if_false] using h
  mass := pad

#print axioms futureBox
#print axioms fromLive
#print axioms fromAway
end Seam.Pool
end

section
section
namespace Seam.Pool
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling


open Reentry.Partial Reentry.Partial.Flex Paired
variable {X H I : Type} {p : X → Path} {w : Path} {q : Vector11}

structure BidRow (I : Type) (p : X → Path) (w : Path) (q : Vector11) where
  choices : Finset I
  pay : I → ℚ
  low : ∀ i ∈ choices,0 ≤ pay i
  pool : I → Finset X
  cost : I → Bool → ℚ
  status : I → Status
  away : ∀ i,(status i).live=false
  access : ∀ t i,Qualified p (target (futureTargets w q) t) (pool i) (status i) (cost i)
  mass : I → ℚ
  major : ∀ i,cost i false ≤ mass i

namespace BidRow
def asBlend (a : BidRow I p w q) (t : SampleIndex) :
    Blend I p (target (futureTargets w q) t) where
  choices := a.choices
  pay := a.pay
  low := a.low
  row i := fromAway (a.access t i) (a.away i) _ (a.major i)

def M (a : BidRow I p w q) := ∑ i ∈ a.choices,a.pay i * a.mass i
def b (a : BidRow I p w q) := ∑ i ∈ a.choices,a.pay i * a.cost i true
def fees (a : BidRow I p w q) := (a.M-12*a.b,a.b)

def ofBox (Z : H → Finset X) (o : I → Wide.Bids H) (j : H)
    (T : Finset I) (v : I → ℚ) (low : ∀ i ∈ T,0 ≤ v i)
    (cost : I → Bool → ℚ) (st : I → Status) (away : ∀ i,(st i).live=false)
    (access : ∀ t i,Qualified p (target (futureTargets w q) t)
      (Wide.pairBox p Z (target (futureTargets w q) t) (o i) j) (st i) (cost i))
    (mass : I → ℚ) (major : ∀ i,cost i false ≤ mass i) : BidRow I p w q where
  choices := T
  pay := v
  low := low
  pool i := Wide.pairBox p Z w (o i) j
  cost := cost
  status := st
  away := away
  access t i := by simpa only [futureBox] using access t i
  mass := mass
  major := major

def restReady : List (BidRow I p w q) → Prop
  | [] => True
  | a::L => (32+6*((L.length+1:ℕ):ℚ))*a.b ≤ a.M ∧ restReady L

theorem ready (L : List (BidRow I p w q)) (t : SampleIndex) (h : restReady L) :
    Blend.reserved (L.map (fun a => asBlend a t)) := by
  induction L with
  | nil => trivial
  | cons a L ih =>
    rw [List.map_cons,Blend.reserved,List.length_map]
    exact ⟨h.1,ih h.2⟩

theorem common (L : List (BidRow I p w q)) (t : SampleIndex) :
    (L.map (fun a => asBlend a t)).map Blend.fees=L.map fees := by
  rw [List.map_map]
  rfl

#print axioms ofBox
#print axioms ready
#print axioms common
end BidRow
end Seam.Pool
end

namespace Seam.Pool
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling


namespace BidRow
variable {X I N : Type} {p : X → Path} {w : Path} {q : Vector11}

def draws (v : Vector11 → ℚ) : List (BidRow I p w q) →
    (List (Blend.Draw X Vector11) → ℚ) → ℚ
  | [],f => f []
  | a::L,f =>
    ∑ i ∈ a.choices,a.pay i * ∑ z ∈ a.pool i ×ˢ (univ : Finset PhysicalRanks.Column),
      (∑ j,v j * draws v L (fun y => f ((z.1,z.2,j)::y)))/1020

theorem drawsEq (v : Vector11 → ℚ) (L : List (BidRow I p w q)) (t : SampleIndex)
    (f : List (Blend.Draw X Vector11) → ℚ) :
    draws v L f = Blend.spin v (L.map (fun a => asBlend a t)) f := by
  induction L generalizing f with
  | nil => rfl
  | cons a L ih => simp only [draws,List.map_cons,Blend.spin,ih];rfl

theorem charge [Fintype N] [DecidableEq N] (v : Vector11 → ℚ)
    (tot : ∑ j,v j=1) (low : ∀ j,0 ≤ v j)
    (left : ∀ j a,v (Function.update j 9 a)=v j)
    (right : ∀ j a,v (Function.update j 10 a)=v j)
    (C : N → Center.Row p w) (a : BidRow I p w q)
    (L : List (BidRow I p w q)) (bound : restReady L)
    (cost : ∀ g ∈ a::L,12*g.b ≤ g.M)
    (size : Fintype.card N + (a::L).length ≤ 78) :
    (∑ z : SampleIndex × (N → Rim.Draw Vector11), (scale 0 * Rim.drawMass v z.2) *
      ∑ x ∈ Center.pool C,draws v (a::L)
        (fun y => if Center.suffix (routed (futureRouting q) z.1)
          (fun u => (z.2 u).1) (fun u => (z.2 u).2)
          p (target (futureTargets w q) z.1) x y then 1 else 0)) ≤
      (∏ i,(C i).M) * Signed.mix (((a::L).map fees).map unspent)
        (positiveParts 0 (RimArithmetic.transfer (Fintype.card N))) 0 := by
  have rates : ∀ b ∈ (a::L).map fees,0 ≤ b.1 ∧ 0 ≤ b.2 := by
    intro b hb
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hb
    let t : SampleIndex := ⟨⟨[false,false,false,false],(memWords _ _).mpr rfl⟩,
      ⟨[false,false,false,false],(memWords _ _).mpr rfl⟩,(false,false,⟨0,⟨0,by decide⟩⟩),0,0⟩
    exact ⟨sub_nonneg.mpr (cost g hg),(g.asBlend t).positive⟩
  refine le_trans ?_ (physical w q v tot low left right C
    (fun t => L.map (fun b : BidRow I p w q => asBlend b t)) (fun t => ready L t bound)
    (asBlend a) ((a::L).map fees) (fun t => common (a::L) t) rates (by rw [List.length_map];exact size))
  apply le_of_eq
  apply sum_congr rfl
  intro z _
  simp only [drawsEq v (a::L) z.1,List.map_cons]

#print axioms charge
end BidRow
end Seam.Pool
end

namespace Seam.Pool
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling


open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide.History2754
variable {X : Type} {p : X → Path} {w a : Path} {s : Status}
    {u b : ℕ} {key : X → Fin u} {T : Finset X} {M : ℚ} (q : Vector11) (t : SampleIndex)

theorem targetSite (w : Path) (k : ℕ) (hk : k ≤ 36) :
    (target (futureTargets w q) t).site k=w.site k :=
  through36 w t.1 t.2.1 t.2.2.1.1 t.2.2.1.2.1 k hk

theorem targetDir (w : Path) (k : ℕ) (hk : k < 36) :
    (target (futureTargets w q) t).dir k=w.dir k := by
  simp only [target,futureTargets,futurePath,if_pos hk]

theorem priorHistory (hb : b ≤ 9) (h : Paired.History p key w T b M s) :
    Paired.History p key (target (futureTargets w q) t) T b M s := by
  refine ⟨?_,?_⟩
  · rw [targetSite q t w (4*b) (by omega)]
    exact h.1
  have e := h.2
  cases s with
  | centered => exact e
  | pending =>
    refine ⟨e.1,fun x hx => ?_⟩
    rw [targetSite q t w 0 (by decide)]
    exact e.2 x hx
  | released i j rad mark =>
    obtain ⟨cap,l,hj,ok,rel,pin⟩ := e
    refine ⟨cap,l,hj,ok,fun x hx => ?_,pin⟩
    rw [Released,targetSite q t w (4*i+j+1) (by omega)]
    exact rel x hx

theorem priorModels {r : Run} (hb : b ≤ 32) (h : Models a w b r) :
    Models a (target (futureTargets w q) t) b r := by
  refine ⟨h.1,fun i hi => ?_⟩
  rw [slot,event,targetSite q t w (b+i) (by omega),targetDir q t w (b+i) (by omega)]
  exact h.2 i hi

theorem priorChoice {r : Choice} (h : Choice.Matches a w 28 r) :
    Choice.Matches a (target (futureTargets w q) t) 28 r := by
  refine ⟨priorModels q t (by decide) h.1,?_⟩
  have e := h.2
  cases r with
  | plain => trivial
  | muted i outer bit =>
    obtain ⟨l,hp,hx,hy⟩ := e
    refine ⟨l,hp,?_,?_⟩
    · rw [targetSite q t w (28+i) (by omega),targetDir q t w (28+i-1) (by omega)]
      exact hx
    rw [targetDir q t w (28+i) (by omega)]
    exact hy

#print axioms priorHistory
#print axioms priorChoice
end Seam.Pool
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
