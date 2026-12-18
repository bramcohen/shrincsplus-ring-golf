import Uniform2754ChainRepairPhysicalStamps
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.Repair.Hybrid
open Contacts Cover PhysicalRanks Finset Paired Paths _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000
variable {H : Type} [DecidableEq H] {V A : Finset H} {t : H → Ticket}
variable {s q z : ℕ} {w : Contacts.Path}
variable {d : Fin 4} {j r g : ℕ} {a : H → Contacts.Path}

abbrev Sketch := Option (ℕ × ℕ × ℕ × ℕ × List ℕ)
def sketch : Record H → Sketch
  | .direct _ => none
  | .ordered ys b h l _ xs => some (ys.length,b,h,l,xs.map Prod.snd)
def labels : Record H → List (Finset H)
  | .direct i => [{i}]
  | .ordered ys _ _ _ _ xs => ys ++ xs.map (fun a => {a.1})
def Sketch.size : Sketch → ℕ
  | none => 1
  | some (y,_,_,_,xs) => y + xs.length

theorem sketch_size (u : Record H) : (sketch u).size = (labels u).length := by
  cases u <;> simp [sketch,Sketch.size,labels]

theorem sorted_labels (s r j : ℕ) (d : Fin 4) (ys : List (Finset H)) :
    (sortedStamps s d j r ys).map Prod.snd = ys := by
  induction ys generalizing r j with
  | nil => rfl
  | cons U ys ih => simp [sortedStamps,ih]

theorem packet_labels (s : ℕ) (d : Fin 4) (xs : Packet H) :
    (packetStamps s d xs).map Prod.snd = xs.map (fun a => {a.1}) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => cases a; simp [packetStamps,ih]

theorem record_labels (s r : ℕ) (d : Fin 4) (u : Record H) :
    (u.stamps s r d).map Prod.snd = labels u := by
  cases u <;> simp [Record.stamps,sorted_labels,packet_labels,labels]

theorem packet_inj {xs ys : Packet H} (h : xs.map Prod.snd=ys.map Prod.snd)
    (k : xs.map (fun a => ({a.1}:Finset H))=ys.map (fun a => {a.1})) : xs=ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons u xs ih =>
    obtain ⟨i,j⟩ := u
    cases ys with
    | nil => simp at h
    | cons v ys =>
      obtain ⟨a,b⟩ := v
      simp at h k
      exact congrArg₂ List.cons (Prod.ext k.1 h.1) (ih h.2 k.2)

theorem cutLists {α : Type} {xs ys as' bs' : List α} (h : xs.length=ys.length)
    (e : xs++as'=ys++bs') : xs=ys ∧ as'=bs' := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons u xs ih =>
    cases ys with
    | nil => simp at h
    | cons v ys =>
      simp at e h
      obtain ⟨rfl,rfl⟩ := ih h e.2
      exact ⟨e.1 ▸ rfl,rfl⟩
#print axioms packet_inj
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.Repair.Hybrid
