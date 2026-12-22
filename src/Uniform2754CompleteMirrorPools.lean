import Uniform2754CompleteReparent
import Uniform2754CompleteReflect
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

namespace Coins.Account.FirstUse
open PhysicalRanks Paired Wide.Repair.Hybrid

variable {t i j : ℕ} {z : ℤ} {y : Site}

def atCut (t : ℕ) (y : Site) (a : Tape) : Seed := (Coins.backward a t y,a)

theorem atCutSite (a : Tape) : (play (atCut t y a)).site t = y :=
  Coins.right ..

theorem atCutInj (t : ℕ) (y : Site) : Function.Injective (atCut t y) :=
  fun _ _ e => congrArg Prod.snd e

def history (t : ℕ) (y : Site) (p : Tape × Tape) (d : ℕ) :=
  Reentry.event (play (atCut t y p.2)) (play (atCut t y p.1)) (t+d)

theorem historyEq (t : ℕ) (y y' : Site) (p : Tape × Tape) :
    history t y' (mirrors t p) = history t y p := by
  funext d
  exact carrierEvent t (t+d) (by omega) p.2 p.1 y y'

def carriers (t : ℕ) (y : Site) (w : Tape) (P : (ℕ → Reentry.Event) → Prop) :=
  (univ.filter (fun a : Tape => P (history t y (w,a)))).image (atCut t y)

theorem carrierCard (t : ℕ) (y y' : Site) (w : Tape) (P : (ℕ → Reentry.Event) → Prop) :
    (carriers t y' (mirror t w) P).card = (carriers t y w P).card := by
  rw [carriers,carriers,card_image_of_injective _ (atCutInj ..),
    card_image_of_injective _ (atCutInj ..)]
  symm
  apply card_bij (fun a _ => mirror t a)
  · intro a ha
    rw [mem_filter] at ha ⊢
    exact ⟨mem_univ _,(historyEq t y y' (w,a)).symm ▸ ha.2⟩
  · intro a _ b _ e
    exact (mirrorTwice t).injective e
  · intro a ha
    rw [mem_filter] at ha
    refine ⟨mirror t a,mem_filter.mpr ⟨mem_univ _,?_⟩,mirrorTwice t a⟩
    have eq := historyEq t y' y (mirror t w,a)
    simp only [mirrors,mirrorTwice t w] at eq
    rw [eq]
    exact ha.2

theorem prefixSite (a : Tape) (hi : t ≤ 45) (lo : i ≤ t) :
    (play (atCut t y (mirror t a))).site i = (play (atCut t y a)).site i := by
  induction lo using Nat.decreasingInduction with
  | self => rw [atCutSite,atCutSite]
  | of_succ i lt ih =>
    rw [(play _).follows,(play _).follows] at ih
    have bit : (play (atCut t y (mirror t a))).dir i = (play (atCut t y a)).dir i :=
      earlierBit a lt hi
    rw [bit] at ih
    exact moveInjective _ ih

theorem frameEq (a : Tape) (hi : i+1 ≤ 45) :
    frame (play (atCut (i+1) y (mirror (i+1) a))) i =
      frame (play (atCut (i+1) y a)) i := by
  have bit : (play (atCut (i+1) y (mirror (i+1) a))).dir i = (play (atCut (i+1) y a)).dir i :=
    earlierBit a (by omega) hi
  unfold frame Sibling
  rw [prefixSite a hi (by omega),bit]

theorem dormantEq (a : Tape) (hi : i+1 ≤ 45) :
    dormantPool (play (atCut (i+1) y (mirror (i+1) a))) i j =
      dormantPool (play (atCut (i+1) y a)) i j := by
  have f := frameEq (y:=y) a hi
  have eq := congrArg FrameOf.site f
  unfold dormantPool
  apply filter_congr
  intro x _
  unfold route
  simp only [f,show Sibling (play (atCut (i+1) y (mirror (i+1) a))) i =
    Sibling (play (atCut (i+1) y a)) i from eq]

def markerPool (w : Contacts.Path) (i j : ℕ) (z : ℤ) :=
  univ.filter (fun x : Seed => markAt (play x) w i j z)

theorem markerEq (a : Tape) (hi : i+1 ≤ 45) :
    markerPool (play (atCut (i+1) y (mirror (i+1) a))) i j z =
      markerPool (play (atCut (i+1) y a)) i j z := by
  unfold markerPool markAt
  rw [frameEq a hi]

theorem filteredEntry (A : Finset Seed) (w : Contacts.Path) (early : i+1 ≤ 26)
    (small : j ≤ 8) (outer : z < size j) :
    Entry play w (A.filter fun x => markAt (play x) w i j z) (i+1) (if z=0 then 9 else 10) j (2^46) := by
  have aux (T : Finset Seed) (all : ∀ x∈T,markAt (play x) w i j z) :
      Entry play w T (i+1) (if z=0 then 9 else 10) j (2^46) := by
    apply ordinary early small outer _ all
    exact freeSource (by omega) (fun x hx y hy =>
      FrameOf.siteUnique (all x hx).2.2 (all y hy).2.2)
  apply aux
  intro x hx
  exact (mem_filter.mp hx).2

theorem markerEntry (w : Contacts.Path) (early : i+1 ≤ 26)
    (small : j ≤ 8) (outer : z < size j) :
    Entry play w (markerPool w i j z) (i+1) (if z=0 then 9 else 10) j (2^46) :=
  filteredEntry univ w early small outer

/-- The cut price may use the full carrier history and all three families
of pool sizes, without a direction-dependent orientation correction. -/
def dataAt (i : ℕ) (y : Site) (p : Tape × Tape) :=
  (history (i+1) y p,
   fun (j : ℕ) (z : ℤ) => (markerPool (play (atCut (i+1) y p.1)) i j z).card,
   fun j => (dormantPool (play (atCut (i+1) y p.1)) i j).card,
   fun P => (carriers (i+1) y p.1 P).card)

theorem dataEq (hi : i+1 ≤ 45) (y : Site) (p : Tape × Tape) :
    dataAt i y (mirrors (i+1) p) = dataAt i y p := by
  unfold dataAt
  rw [historyEq _ y y]
  simp only [mirrors,markerEq _ hi,dormantEq _ hi,carrierCard (i+1) y y]

theorem priceReflection (hi : i+1 ≤ 45) (y : Site) (b : Bool) (j : ℕ)
    (price : ((ℕ → Reentry.Event) × (ℕ → ℤ → ℕ) × (ℕ → ℕ) ×
      (((ℕ → Reentry.Event) → Prop) → ℕ)) → ℚ)
    (nn : ∀ p, 0 ≤ price (dataAt i y p)) :
    avg (fun p => price (dataAt i y (force (i+1) b j p))) ≤
      2^(j-1) * avg (fun p => price (dataAt i y p)) :=
  forcedCost (fun p => price (dataAt i y p)) nn (i+1) b
    (fun p => congrArg price (dataEq hi y p)) j

#print axioms priceReflection
#print axioms markerEntry

theorem dormantCost (w : Contacts.Path) (early : i+1 ≤ 26) (small : j ≤ 8) :
    ((dormantPool w i j).card:ℚ) * 2^j ≤ 2^45 := by
  have h := sparseCount (dormantEntry w early small).mass
  refine (mul_le_mul_of_nonneg_right h (by positivity : (0:ℚ) ≤ 2^j)).trans ?_
  rw [pow_succ,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  ring_nf
  exact le_rfl


theorem outwardCount {S D : Finset Seed} (early : i+1 ≤ 26) (small : j ≤ 8)
    (all : ∀ x∈S,outwardSeed w i j x)
    (lands : ∀ x∈S,reparent w i j x ∈ D)
    (fixed : ∀ x∈D,route w i j x) :
    (S.card:ℚ) ≤ 2^45 := by
  have h := sparseCount (routeEntry early small fixed).mass
  have e := preimageBound all lands
  have c : (S.card:ℚ) ≤ (D.card:ℚ)*2^j := by exact_mod_cast e
  refine c.trans ((mul_le_mul_of_nonneg_right h (by positivity : (0:ℚ) ≤ 2^j)).trans ?_)
  rw [pow_succ,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  ring_nf
  exact le_rfl

theorem outwardHalf {S : Finset Seed} (early : i+1 ≤ 26) (small : j ≤ 8)
    (all : ∀ x∈S,outwardSeed w i j x) :
    (S.card:ℚ) ≤ 2^45 := by
  apply outwardCount early small all (D:=S.image (reparent w i j))
    (fun x hx => mem_image_of_mem _ hx)
  intro y hy
  obtain ⟨x,_,rfl⟩ := mem_image.mp hy
  exact routed x (by omega)

#print axioms outwardHalf

end Coins.Account.FirstUse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
