import Uniform2752NonceExtract

/-! See NonceOrderedRanks2752. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
set_option exponentiation.threshold 5000


open ShrincsGolf _root_.Alias29.U2754.Images
open Uniform2752.Reader.PM
open Uniform2754.Calls.Wire (Ring)
open Short2755.Primary.RootGame.FitsCert (P)
attribute [local irreducible] Bank.book
open Uniform2754.Calls.Wire (Label widen unary half)
open Physical (packed owners owner_cases)
open MenuRisk (Width)

open Installed.Supplier (Cache VariableSlot)
open Physical (Slot)

def column {p : P} {t : Fin 6} (S : Finset (Rank p t)) (v : Rank p t → Alphabet) :=
  (S.sort (· ≤ ·)).map (fun i => wireLabel (v i))

theorem columnIndex {p : P} {t : Fin 6} (S : Finset (Rank p t))
    (v : Rank p t → Alphabet) :
    ∃ e : Fin (column S v).length ↪ Rank p t,
      ∀ j, e j ∈ S ∧ (column S v).get j = wireLabel (v (e j)) := by
  let l := S.sort (· ≤ ·)
  let castIdx : Fin (column S v).length → Fin l.length :=
    fun i => ⟨i.val,by simpa only [l,column,List.length_map] using i.isLt⟩
  let e : Fin (column S v).length ↪ Rank p t :=
    ⟨fun i => l.get (castIdx i),by
      intro i j eq
      have h : castIdx i = castIdx j :=
        List.nodup_iff_injective_get.mp (S.sort_nodup (· ≤ ·)) eq
      exact Fin.ext (congrArg Fin.val h)⟩
  refine ⟨e,fun i => ⟨(Finset.mem_sort _).mp (List.get_mem l (castIdx i)),?_⟩⟩
  simp only [column,List.get_eq_getElem,List.getElem_map]
  rfl

theorem columnEq {p : P} {t : Fin 6} {S T : Finset (Rank p t)}
    {v w : Rank p t → Alphabet} (same : S = T)
    (eq : ∀ i ∈ S, v i = w i) : column S v = column T w := by
  subst T
  unfold column
  apply List.map_congr_left
  intro i hi
  rw [eq i ((Finset.mem_sort _).mp hi)]

def OrderedSlots (c : Cache) (p : P) (l : Width.Labels (width p) Alphabet) :=
  ∀ s : Slot, s.p = widen (packed p) → VariableSlot s →
    c.labels s = [] ∨ ∃ (o : Owner p) (t : Fin 6) (d : Fin 8)
      (S : Finset (Rank p t)), c.labels s = column S (l o t d)

theorem columnRanks {c : Cache} {p : P} {l : Width.Labels (width p) Alphabet}
    (slots : OrderedSlots c p l) : Extracts c p l := by
  intro s hp hv
  rcases slots s hp hv with empty | ⟨o,t,d,S,eq⟩
  · let o : Owner p := ⟨0,by rw [ownerCount]; rcases owner_cases p with e|e|e <;> omega⟩
    rw [empty]
    exact ⟨o,0,0,⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩,fun i => Fin.elim0 i⟩
  · rw [eq]
    obtain ⟨index,he⟩ := columnIndex S (l o t d)
    exact ⟨o,t,d,index,fun i => (he i).2⟩

#print axioms columnIndex
#print axioms columnEq
#print axioms columnRanks
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
