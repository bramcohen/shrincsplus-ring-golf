import Alias29ContactsPairAdvance
import Alias29ContactsLaw
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 6000

abbrev Role := Option (Fin 4 × Bool)

def assigned (a w : Path) (s : ℕ) : Role → Prop
  | none => True
  | some (i,o) => 0 < s+i.val ∧
      a.site (s+i.val)=pairSite (w.site (s+i.val)) (w.dir (s+i.val-1)) o

def flipWord (w : Path) (s : ℕ) (i : Fin 4) :=
  w.dir (s+i.val-1) != w.dir (s+i.val)

def offers (g : Status) (u b : ℕ) (f : Fin 4 → Bool) : Role → List Choice
  | none => (menu g u b).map Choice.plain
  | some (i,o) => if g.live ∨ i.val < starts u b then []
      else Choice.reserved i.val o (f i)

def sector {X : Type} (p : X → Path) (w : Path) (b : ℕ) (S : Finset X) (r : Choice) :=
  S.filter (fun x => Choice.Matches (p x) w (4*b) r)

variable {X : Type} {u b : ℕ} {p : X → Path} {key : X → Fin u}
  {w : Path} {S : Finset X} {g : Status} {M : ℚ}

theorem allPaid (r : Choice) :
    Available r.radius (r.shape.finalBit-1) true := by
  cases r with
  | plain r => cases h : r.wide <;> simp [Choice.radius,h,Available]
  | muted i o z => cases o <;> simp [Choice.radius,Available]

theorem cover (hu : Width u) (hw : (w.site 0).val < u)
    (hp : ∀ x ∈ S, ((p x).site 0).val < u) (hb : b<11)
    (old : History p key w S b M g) (x : X) (hx : x ∈ S)
    {l : Role} (a : assigned (p x) w (4*b) l) :
    ∃ i : Fin (offers g u b (flipWord w (4*b)) l).length,
      x ∈ sector p w b S ((offers g u b (flipWord w (4*b)) l).get i) := by
  suffices z : ∃ r ∈ offers g u b (flipWord w (4*b)) l,
      Choice.Matches (p x) w (4*b) r by
    obtain ⟨r,k,m⟩ := z
    obtain ⟨i,e⟩ := List.mem_iff_get.mp k
    exact ⟨i,mem_filter.mpr ⟨hx,by rwa [e]⟩⟩
  cases l with
  | none =>
    obtain ⟨r,h⟩ := classify (p x) w (4*b)
    have g' : Choice.Matches (p x) w (4*b) (.plain r) := ⟨h,trivial⟩
    have z : x ∈ sector p w b S (.plain r) := mem_filter.mpr ⟨hx,g'⟩
    have k := (advance hu hw hp hb old (filter_subset _ S) ⟨x,z⟩
      (r:=.plain r) (fun _ hy => (mem_filter.mp hy).2) true (allPaid _)).1
    exact ⟨_,List.mem_map.mpr ⟨r,k,rfl⟩,g'⟩
  | some y =>
    obtain ⟨i,o⟩ := y
    obtain ⟨t,m⟩ := a
    have z := Choice.assign i.isLt t m
    have k : Demand (p x) w (4*b+i.val) := Or.inr ⟨4*b+i.val-1,o,by omega,m⟩
    have e := (priceOrigin (b:=⟨b,hb⟩) (j:=i) hu (hp x hx) hw k (w.site 0)).1
    have n : g.live≠true := by
      intro h
      have q := (old.1 x hx).mpr h
      exact noActivationFromCenter (unitTape (p x)) w (h:=()) (t:=4*b) q i.val
        (by omega) (siteFar m)
    rw [offers,if_neg (not_or.mpr ⟨n,not_lt.mpr e⟩)]
    exact z

#print axioms cover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
