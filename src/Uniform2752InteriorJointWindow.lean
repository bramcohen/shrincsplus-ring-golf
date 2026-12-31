import Uniform2752InteriorJointEnds
import Uniform2752InteriorBandMixShape
import Uniform2752InteriorBandSieveUpperRef

/-! JointWindow2752. Precisely the rates used by a first-date table. -/
namespace Uniform2752InteriorBandFirstTerms
open Uniform2752InteriorBandSieveUpperRef
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000

def WindowOK (rows : List (Nat × List Nat)) (F : Front) (cap n : Nat) : Prop :=
  ∀ r, F.rate n cap ≤ r → r ≤ F.rate 0 cap →
    ∃ v xs, upper rows r = some (v :: xs) ∧ xs.length ≤ 6

theorem rangeAt (F : Front) (cap n r : Nat) (lo : F.rate n cap ≤ r)
    (hi : r ≤ F.rate 0 cap) : ∃ c ≤ n, F.rate c cap = r := by
  induction n with
  | zero => exact ⟨0, le_rfl, le_antisymm lo hi⟩
  | succ n ih =>
    by_cases h : F.rate n cap ≤ r
    · obtain ⟨c,hc,e⟩ := ih h
      exact ⟨c,by omega,e⟩
    · refine ⟨n+1,le_rfl,?_⟩
      unfold Front.rate at lo h ⊢
      omega

private theorem sequenceOK (f : Nat → Option (List Nat)) (l : List Nat)
    (ok : ∀ i ∈ l, ∃ y, f i = some y) : ∃ ys, l.mapM f = some ys := by
  induction l with
  | nil => exact ⟨[],rfl⟩
  | cons i l ih =>
    obtain ⟨y,hy⟩ := ok i (by simp)
    obtain ⟨ys,hs⟩ := ih fun j hj => ok j (by simp [hj])
    exact ⟨y :: ys,by simp [List.mapM_cons,hy,hs]⟩

theorem success_iff {rows : List (Nat × List Nat)} {F : Front}
    {cap k n : Nat} (hk : k ≤ n+1) :
    (∃ table, firstTerms rows F cap k n = some table) ↔ WindowOK rows F cap n := by
  constructor
  · rintro ⟨t,ht⟩ r lo hi
    obtain ⟨c,hc,rfl⟩ := rangeAt F cap n r lo hi
    obtain ⟨v,xs,e,len,_⟩ := first_bound ht hc
    exact ⟨v,xs,e,len⟩
  · intro ok
    have mix : ∀ c ≤ n, ∃ y, mixAt rows F cap c = some y := by
      intro c hc
      obtain ⟨v,xs,e,len⟩ := ok (F.rate c cap) (by unfold Front.rate; omega)
        (by unfold Front.rate; omega)
      simp [mixAt,e,wmix,len]
    obtain ⟨v,hv⟩ := sequenceOK (mixAt rows F cap) (List.range k)
      fun i hi => mix i (by have := List.mem_range.mp hi; omega)
    by_cases h : k ≤ n
    · obtain ⟨w,hw⟩ := sequenceOK (fun i => mixAt rows F cap (k+i))
        (List.range (n+1-k)) fun i hi => mix (k+i) (by have := List.mem_range.mp hi; omega)
      cases w <;> simp [firstTerms,hv,h,hw]
    · simp [firstTerms,hv,h]

private theorem lookupKey (l : List Nat) (v : Nat → List Nat) (r : Nat) (hr : r ∈ l) :
    upper (l.map fun i => (i,v i)) r = some (v r) := by
  induction l with
  | nil => simp at hr
  | cons a l ih =>
    by_cases e : a = r
    · subst a
      simp [upper,List.find?_cons]
    · have tail := ih ((List.mem_cons.mp hr).resolve_left (Ne.symm e))
      simpa [upper,List.find?_cons,e] using tail

def keysFor (F : Front) (cap n : Nat) (v : Nat → List Nat) :=
  ((List.range (F.rate 0 cap + 1 - F.rate n cap)).map
    (fun i => F.rate n cap + i)).map fun r => (r,v r)

theorem keysLookup (F : Front) (cap n : Nat) (v : Nat → List Nat) (r : Nat)
    (lo : F.rate n cap ≤ r) (hi : r ≤ F.rate 0 cap) :
    upper (keysFor F cap n v) r = some (v r) := by
  apply lookupKey
  exact List.mem_map.mpr ⟨r - F.rate n cap,List.mem_range.mpr (by omega),by omega⟩

theorem sieveLength (q r first : Nat) (triple : Bool) (K : Nat → Nat) :
    (upperRef q r first triple K).length = if triple then 3 else 7 := by
  cases triple with
  | true => rfl
  | false =>
    change ((sieveRef q r K).getD (min first 2) []).length = 7
    have h : min first 2 < (sieveRef q r K).length := by
      simp only [sieveRef,List.length_map,List.length_range]
      omega
    rw [List.getD_eq_getElem _ _ h]
    simp only [sieveRef,List.getElem_map,List.length_map,List.length_range]

end Uniform2752InteriorBandFirstTerms

namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands.Dated
open Boundary Uniform2752InteriorBandFirstTerms Uniform2752InteriorBandSieveUpperRef
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000

structure Menu where
  front : Front
  cap : ℕ
  first : ℕ
  triple : Bool
  K : ℕ → ℕ

def menuRows (q b : ℕ) (m : Menu) :=
  keysFor m.front m.cap (before b) fun r => upperRef q r m.first m.triple m.K

theorem menuOK (q b : ℕ) (m : Menu) :
    WindowOK (menuRows q b m) m.front m.cap (before b) := by
  intro r lo hi
  unfold menuRows
  rw [keysLookup _ _ _ _ _ lo hi]
  have len := sieveLength q r m.first m.triple m.K
  cases e : upperRef q r m.first m.triple m.K with
  | nil =>
    rw [e,List.length_nil] at len
    split at len <;> omega
  | cons x xs =>
    refine ⟨x,xs,rfl,?_⟩
    rw [e,List.length_cons] at len
    split at len <;> omega

def sieveTable (q b : ℕ) (m : Menu) : List (List ℕ) :=
  (firstTerms (menuRows q b m) m.front m.cap (centers b) (before b)).getD []

theorem sieveTable_eq (q b : ℕ) (m : Menu) :
    firstTerms (menuRows q b m) m.front m.cap (centers b) (before b) =
      some (sieveTable q b m) := by
  have hk : centers b ≤ before b + 1 := by
    unfold centers before
    split_ifs <;> omega
  obtain ⟨t,ht⟩ := (success_iff hk).mpr (menuOK q b m)
  unfold sieveTable
  rw [ht]
  rfl

def fill (q : ℕ) (c : Case) (a : Data) (m : ℕ → Menu) : Data :=
  { a with flags := fun b => (a.flags b).map fun x =>
      { x with mix := sieveTable q (c.2.2/4) (m x.f) } }

theorem fillRows (q : ℕ) (c : Case) (a : Data) (m : ℕ → Menu) :
    Rows c (fill q c a m) (fun f => sieveTable q (c.2.2/4) (m f)) := by
  intro x hx
  unfold fill at hx
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
  exact ⟨rfl,_,_,_,sieveTable_eq q (c.2.2/4) (m y.f)⟩

end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands.Dated
