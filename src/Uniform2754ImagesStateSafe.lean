import Uniform2754ImagesStateInvariant
namespace Uniform2754.Calls.Stream
variable {V W S T : Type}
theorem alternatingInv {l : S → Option (V × S)} {u : T → Option (V × T)}
    {A : S → Prop} {B : T → Prop} (a : preserves l A) (b : preserves u B) :
    preserves (alternate l u) (fun z => A z.2.1 ∧ B z.2.2) := by
  rintro ⟨i,s,t⟩ v z ⟨g,h⟩ e
  rw [alternate] at e
  split at e
  · obtain ⟨⟨x,y⟩,q,eq⟩ := Option.map_eq_some_iff.mp e; cases eq
    exact ⟨a _ _ _ g q,h⟩
  · obtain ⟨⟨x,y⟩,q,eq⟩ := Option.map_eq_some_iff.mp e; cases eq
    exact ⟨g,b _ _ _ h q⟩

theorem emitInv (r : V → V → Bool) (f : V × V → W) (n : ℕ)
    {next : S → Option (V × S)} {I : S → Prop} (h : preserves next I) :
    preserves (emitOne r next f) (fun z => z.1.position + z.1.fuel = n+n ∧ I z.2) := by
  rintro ⟨d,s⟩ v z ⟨b,e⟩ q
  simp only [emitOne] at q
  cases k : drive r next d.fuel d.position 1 d.buffer d.pending s with
  | none => simp [k] at q
  | some w =>
    obtain ⟨⟨l,c⟩,t⟩ := w
    have u := driveInv r next h _ _ _ _ _ _ _ _ e k
    cases l with
    | nil => simp [k] at q
    | cons x xs =>
      cases xs with
      | cons => simp [k] at q
      | nil =>
        simp [k] at q
        obtain ⟨_,rfl⟩ := q
        exact ⟨u.2.trans b,u.1⟩
#print axioms emitInv
end Uniform2754.Calls.Stream
