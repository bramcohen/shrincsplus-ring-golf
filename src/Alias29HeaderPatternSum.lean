import Alias29HeaderFixed
import Mathlib.Data.Finset.Powerset
namespace Alias29.Header.Price
open Finset
noncomputable section
variable {q u z : ℕ} {Ω : Type} [Fintype Ω] [DecidableEq Ω] {s : Stream q} {d : Draw Ω}
attribute [local irreducible] alive hit expU price
set_option maxHeartbeats 900000

def edge : Finset ℕ := {0,16}
def mid : Finset ℕ := range 17 \ edge
def edgeSet (s : Stream q) := witnessKeys s ∩ edge
def midSet (s : Stream q) := witnessKeys s \ edge

theorem edge_count (s : Stream q) : (edgeSet s).card = ends s := by
  rw [← ends_count,edgeSet]
  have he : witnessKeys s ∩ edge =
    (witnessKeys s).filter (fun c => c=0 ∨ c=16) := by ext; simp [edge]
  rw [he]
  have e (L : Finset ℕ) : L.card = ∑ _i ∈ L, (1:ℕ) := by simp
  rw [e,sum_filter]

theorem mid_count (s : Stream q) : (midSet s).card = interiors s := by
  have h : (midSet s).card + (edgeSet s).card = (witnessKeys s).card :=
    card_sdiff_add_card_inter _ _
  rw [active_count,edge_count] at h
  omega

theorem mid_mem (s : Stream q) : midSet s ⊆ mid := by
  intro x h
  obtain ⟨a,b⟩ := mem_sdiff.mp h
  exact mem_sdiff.mpr ⟨(mem_filter.mp a).1,b⟩

theorem edge_mem (s : Stream q) : edgeSet s ⊆ edge :=
  fun _ h => (mem_inter.mp h).2

theorem pair_eq {s' : Stream q} (hm : midSet s' = midSet s) (he : edgeSet s' = edgeSet s) :
    witnessKeys s' = witnessKeys s := by
  have h (s : Stream q) : witnessKeys s = midSet s ∪ edgeSet s := by
    ext i
    simp only [midSet,edgeSet,mem_union,mem_sdiff,mem_inter]
    tauto
  rw [h s',hm,he,← h s]

theorem same_shape {s' : Stream q} (h1 : Rooted s' u) (h2 : Rooted s u) (hu : u ≤ 64)
    (hw : witnessKeys s' = witnessKeys s) : alive s' 5 = alive s 5 := by
  ext i
  rw [pattern s' h1 hu,pattern s h2 hu]
  apply and_congr_right
  intro hi
  have e : ((i+1)/2 ∈ witnessKeys s') ↔ ((i+1)/2 ∈ witnessKeys s) := by rw [hw]
  simp only [witnessKeys,mem_filter,mem_range,show (i+1)/2<17 by omega,true_and] at e
  simp [hot,e]

def realized (u z : ℕ) (d : Draw Ω) (s : Stream q) (v : Fin q → Ω) :=
  Rooted s u ∧ s.z=z ∧ Law s d u ∧ aligned s d s v

def piece (u z : ℕ) (d : Draw Ω) (S : Finset (Fin q → Ω)) (F G : Finset ℕ) : Finset (Fin q → Ω) := by
  classical
  exact S.filter (fun v => ∃ s, realized u z d s v ∧ midSet s = F ∧ edgeSet s = G)

theorem piece_bound (hq : 0 < q) (hq' : q ≤ 78) (hu : u ≤ 64) (hu1 : 0 < u)
    (hu2 : u ∣ R) (z : ℕ) (d : Draw Ω) (S : Finset (Fin q → Ω))
    (F G : Finset ℕ) (a : ℕ) :
    (∑ v ∈ piece u z d S F G, iid d.p v) ≤ perPattern q u F.card G.card a := by
  classical
  by_cases he : (piece u z d S F G).Nonempty
  · obtain ⟨v,hv⟩ := he
    obtain ⟨s,⟨hr,hz,law,_⟩,rfl,rfl⟩ := (mem_filter.mp hv).2
    rw [edge_count,mid_count]
    apply fixed law hu2 hu1 hq hq' (count32 s hr hu)
    intro x hx
    obtain ⟨s',⟨hr',hz',_,_,_,_,ok,h⟩,hm,he⟩ := (mem_filter.mp hx).2
    have hw := pair_eq hm he
    exact ⟨s',hz'.trans hz.symm,same_shape hr' hr hu hw,hw,ok,h⟩
  · rw [not_nonempty_iff_eq_empty.mp he,sum_empty]
    unfold perPattern
    positivity
end
end Alias29.Header.Price
