import Uniform2754TransportHistory
namespace Uniform2754.Menu.Transport.QueueSite.Layout
open Uniform2754.Calls
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 550

abbrev QIndex := Wire.Position × Fin 256 × Fin 5

def quarterCell (b : Base) (i : QIndex) : Cell :=
  let r := Wire.quarter i.1 i.2.1 i.2.2 (encode (b i.1 i.2.1 false)) (encode (b i.1 i.2.1 true))
  ⟨r.packet,r.bound⟩

theorem quarter_index {b c : Base} {i j : QIndex} (e : quarterCell b i = quarterCell c j) :
    i = j := by
  have h := Wire.Ring.unique (congrArg Fin.val e)
  exact Prod.ext (congrArg Wire.Ring.p h) (Prod.ext (congrArg Wire.Ring.site h)
    (congrArg Wire.Ring.nonce h))

def switch (b c : Base) (k : Cell) : Cell :=
  if h : ∃ i, quarterCell b i = k then quarterCell c h.choose
  else if g : ∃ i, quarterCell c i = k then quarterCell b g.choose
  else k

theorem switch_left (b c : Base) (i : QIndex) :
    switch b c (quarterCell b i) = quarterCell c i := by
  unfold switch
  split
  · rename_i h
    rw [quarter_index h.choose_spec]
  · exact False.elim (by rename_i h; exact h ⟨i,rfl⟩)

theorem switch_right (b c : Base) (i : QIndex) :
    switch b c (quarterCell c i) = quarterCell b i := by
  unfold switch
  split
  · rename_i h
    have e := h.choose_spec
    have id : h.choose = i := quarter_index (b:=b) (c:=c) (i:=h.choose) (j:=i) e
    rw [id] at e ⊢
    exact e.symm
  split
  · rename_i h
    rw [quarter_index h.choose_spec]
  · exact False.elim (by rename_i h; exact h ⟨i,rfl⟩)

theorem switch_other {k : Cell} (b c : Base) (h : ∀ a i, quarterCell a i ≠ k) :
    switch b c k = k := by
  rw [switch,dif_neg (not_exists.mpr (h b)),dif_neg (not_exists.mpr (h c))]

theorem twice (b c : Base) : Function.Involutive (switch b c) := by
  intro k
  by_cases hb : ∃ i, quarterCell b i = k
  · obtain ⟨i,rfl⟩ := hb
    rw [switch_left,switch_right]
  by_cases hc : ∃ i, quarterCell c i = k
  · obtain ⟨i,rfl⟩ := hc
    rw [switch_right,switch_left]
  have e : switch b c k = k := by rw [switch,dif_neg hb,dif_neg hc]
  rw [e,e]

def changeBase (b c : Base) : Table ≃ Table where
  toFun T := T ∘ switch b c
  invFun T := T ∘ switch b c
  left_inv T := funext (fun k => congrArg T (twice b c k))
  right_inv T := funext (fun k => congrArg T (twice b c k))

theorem raw_other (b c : Base) (T : Table) (r : Wire.Ring)
    (h : r.row ≠ 1 ∨ r.degree ≠ 7) :
    raw (changeBase b c T) r = raw T r := by
  have eq := switch_other (k:=⟨r.packet,r.bound⟩) b c (by
    intro a i e
    have same := Wire.Ring.unique (congrArg Fin.val e)
    rcases h with row | degree
    · exact row (congrArg Wire.Ring.row same.symm)
    · exact degree (congrArg Wire.Ring.degree same.symm))
  exact congrArg (fun k => label (T k)) eq

#print axioms changeBase
end
end Uniform2754.Menu.Transport.QueueSite.Layout
