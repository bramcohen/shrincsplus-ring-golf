import Uniform2752InteriorBandTariff
import Mathlib

/-! The keys accumulated by pack enumerate every row label
without repetition. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Lanes
open Uniform2752InteriorBandTariff
set_option autoImplicit false

abbrev Label := List ℕ

def add (keys : List Label) (p : Label × ℕ) :=
  if keys.contains p.1 then keys else keys ++ [p.1]

def join (keys : List Label) (r : Row) := r.foldl add keys

def labels (rows : List Row) := rows.foldl join []

private theorem join_nd (ks : List Label) (r : Row) (h : ks.Nodup) :
    (join ks r).Nodup := by
  unfold join
  induction r generalizing ks with
  | nil => exact h
  | cons p ps ih =>
    apply ih
    unfold add
    split
    · exact h
    rename_i miss
    simp at miss
    refine List.nodup_append.mpr ⟨h,List.nodup_singleton _,?_⟩
    intro a ha b hb eq
    rw [List.mem_singleton.mp hb] at eq
    exact miss (eq ▸ ha)

theorem nodup (rows : List Row) : (labels rows).Nodup := by
  suffices h : ∀ ks : List Label, ks.Nodup → (rows.foldl join ks).Nodup from h [] (by simp)
  induction rows with
  | nil => exact fun _ h => h
  | cons r rows ih => exact fun ks h => ih _ (join_nd ks r h)

private theorem mem_join (k : Label) (ks : List Label) (r : Row) :
    k ∈ join ks r ↔ k ∈ ks ∨ k ∈ r.map Prod.fst := by
  unfold join
  induction r generalizing ks with
  | nil => simp
  | cons p ps ih =>
    rw [List.foldl_cons,ih,List.map_cons,List.mem_cons]
    unfold add
    split
    · rename_i h
      simp at h
      by_cases e : k = p.1
      · simp [e,h]
      simp [e]
    simp [or_assoc]

theorem member (rows : List Row) {r : Row} (hr : r ∈ rows)
    {k : Label} (hk : k ∈ r.map Prod.fst) : k ∈ labels rows := by
  suffices h : ∀ ks, k ∈ ks ∨ r ∈ rows → k ∈ rows.foldl join ks from h [] (Or.inr hr)
  clear hr
  induction rows with
  | nil => simp
  | cons t ts ih =>
    intro ks h
    rw [List.foldl_cons]
    apply ih
    rw [mem_join]
    rcases h with h|h
    · exact Or.inl (Or.inl h)
    rcases List.mem_cons.mp h with rfl|m
    · exact Or.inl (Or.inr hk)
    exact Or.inr m

#print axioms nodup
#print axioms member
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Lanes
