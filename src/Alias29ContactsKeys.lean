import Alias29ContactsEnvelope
namespace Short2755.Primary.RootGame.Alias29.PhysicalRanks
open Finset Contacts Contacts.Masks
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

def liftBy (x : Site) (a : End) : End := { a with x := x+a.x }
def twice (x : Site) := x+x

theorem stepAdd (x d : Site) (b : Bool) :
    step (x+d) b = twice x + step d b := by
  apply Fin.ext
  simp only [step,twice,Fin.val_add]
  omega

theorem midAdd (x : Site) (a : End) : (liftBy x a).mid = twice x + a.mid :=
  stepAdd x a.x a.u
theorem oppAdd (x : Site) (a : End) : (liftBy x a).opp = twice x + a.opp :=
  stepAdd x a.x (!a.u)
theorem leafAdd (x : Site) (a : End) : (liftBy x a).leaf = twice (twice x) + a.leaf := by
  rw [End.leaf,midAdd,stepAdd];rfl
theorem sibAdd (x : Site) (a : End) : (liftBy x a).sib = twice (twice x) + a.sib := by
  rw [End.sib,midAdd,stepAdd];rfl

theorem suppliesAdd (x : Site) (a b : End) (i : Fin 4) :
    supplies (liftBy x a) (liftBy x b) i ↔ supplies a b i := by
  simp only [supplies,GuardS,GuardT,GuardR,GuardX,Pair,leafAdd,sibAdd,midAdd,oppAdd,
    stepAdd,add_right_inj]
  rfl

theorem avoidsAdd (x : Site) (a : End) (t : Column) (m : Mask) :
    avoids (liftBy x a) (realize x t) m ↔ avoids a (realize 0 t) m := by
  have e : liftBy x (realize 0 t) = realize x t := by simp [liftBy,realize]
  rw [←e]
  simp only [avoids,suppliesAdd]

abbrev HitKey := ℕ × ℕ
def keyOf (P : End → Prop) : HitKey :=
  (hitsAt realize P 0, ∑ d ∈ shifts, hitsAt realize P d)

def price (k : HitKey) (α p : ℚ) := 1 - (α*k.1+p*k.2) / 1020

theorem localPrice (x : Site) (P Q : End → Prop) (α p : ℚ)
    (translate : ∀ a, P (liftBy x a) ↔ Q a)
    (outside : ∀ s, ¬Support ((s.val : ℤ)-x.val) → ∀ i, P (realize s i)) :
    Masks.cost realize x P α p = price (keyOf Q) α p := by
  have h (d : Site) : hitsAt realize P (x+d) = hitsAt realize Q d := by
    unfold hitsAt
    congr 1
    refine filter_congr (fun i _ => not_congr ?_)
    exact translate (realize d i)
  have center := h 0
  rw [add_zero] at center
  have part : (∑ s ∈ univ.erase x, (hitsAt realize P s : ℚ)) =
      ∑ d ∈ shifts,(hitsAt realize Q d : ℚ) := by
    have sub : regions x ⊆ univ.erase x := by
      intro s m
      exact mem_erase.mpr ⟨by rintro rfl; exact (regionEnd _).1 m,mem_univ _⟩
    rw [←sum_subset sub]
    · unfold regions
      rw [sum_image (add_right_injective x).injOn]
      simp_rw [h]
    · intro s m out
      have e : ¬Support ((s.val : ℤ)-x.val) := fun u => out (loc (mem_erase.mp m).1 u)
      simp [hitsAt,outside s e]
  unfold Masks.cost price keyOf
  rw [center,part,cardColumn]
  push_cast
  rfl

def oneKey (t : Column) (m : Mask) := keyOf (fun a => avoids a (realize 0 t) m)
def twoKey (t u : Column) (m n : Mask) :=
  keyOf (fun a => avoids a (realize 0 t) m ∧ avoids a (realize 0 u) n)

theorem onePrice (x : Site) (t : Column) (m : Mask) (a p : ℚ) :
    Masks.cost realize x (fun v => avoids v (realize x t) m) a p =
    price (oneKey t m) a p :=
  localPrice x _ _ a p (fun v => avoidsAdd x v t m)
    (quietOne realize (fun _ _ => rfl) (realize x t) m)

theorem twoPrice (x : Site) (t u : Column) (m n : Mask) (a p : ℚ) :
    Masks.cost realize x (fun v => avoids v (realize x t) m ∧ avoids v (realize x u) n) a p =
    price (twoKey t u m n) a p :=
  localPrice x _ _ a p (fun v => and_congr (avoidsAdd x v t m) (avoidsAdd x v u n))
    (fun s e i => ⟨quietOne realize (fun _ _ => rfl) (realize x t) m s e i,
        quietOne realize (fun _ _ => rfl) (realize x u) n s e i⟩)

#print axioms onePrice
#print axioms twoPrice
end
end Short2755.Primary.RootGame.Alias29.PhysicalRanks
