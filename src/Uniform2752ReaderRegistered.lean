import Uniform2752ReaderRegistration
import Uniform2752ReaderFamilyHit

/-! Gate coverage for all five linked stages, without any assumption
about the order used by classical choice in gateAt. -/
namespace Uniform2754.Compiler.Tape.ReaderService.Four
open ShrincsGolf
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Outer.Joint.ExtMeterB.Seed
open _root_.Alias29.U2752.Verifier.Leaf (Packet)
open _root_.Alias29.Images.Pk (merge repeatQ pkRootOf)
open Short2755.Primary.RootGame.Alias29.External.Projection (frame)
open PacketLinks
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 10000
attribute [local irreducible] frame

variable {sz : Sizes} {V : Type} (f : Four sz V) (site : Packet → Prop)

def register : Four sz V :=
  { f with U := extended site f.U f.R, pl := PacketLinks.live site f.U f.R f.pl }

def Unfixed (q : Query) :=
  (q ∈ f.R.cells → ¬ f.R.Presc q) ∧ (q ∈ f.U.cells → ¬ f.U.Presc q)

private theorem gate_exists {m : ℕ} (fs : Fin m → Family sz Empty) {q : Query}
    (j : Fin m) (c : (fs j).C) (e : (fs j).decode q = some c) :
    ∃ s, gateAt fs q = some s := by
  unfold gateAt
  rw [dif_pos (show ∃ k, ∃ x, (fs k).decode q = some x from ⟨j,c,e⟩)]
  exact ⟨_,rfl⟩

private theorem hit_gate {q : Query} (h : q ∈ f.R.cells ∨ q ∈ f.U.cells) :
    ∃ s, gateAt f.gates q = some s := by
  rcases h with hr | hu
  · exact gate_exists f.gates 2 (show {q // q ∈ f.R.cells} from ⟨q,hr⟩) (q := q)
      (by change (Outer.Joint.ExtMeterB.Seed.recorded (sz := enlarged sz) (K := Empty) f.R).decode q = _
          simp [Outer.Joint.ExtMeterB.Seed.recorded, hr]; rfl)
  · exact gate_exists f.gates 3 (show {q // q ∈ f.U.cells} from ⟨q,hu⟩) (q := q)
      (by change (upper (K := Empty) f.U f.pl).decode q = _
          simp [upper, hu]; rfl)

private theorem free_of_low {q : Query} (low : Low q) (u : f.Unfixed q)
    (h : q ∈ f.R.cells ∨ q ∈ f.U.cells) : FreeGate f.gates q := by
  obtain ⟨s,hs⟩ := f.hit_gate h
  refine ⟨s,hs,?_⟩
  have eq := (f.gates s.1).dec_enc q s.2 (gateAt_some f.gates hs)
  obtain ⟨j,c⟩ := s
  simp only at eq ⊢
  match j, c, eq with
  | ⟨0,_⟩, r, e => exact (not_ring low r e).elim
  | ⟨1,_⟩, r, e => exact (not_ring low r e).elim
  | ⟨2,_⟩, a, e =>
    let b : {q // q ∈ f.R.cells} := a
    have he : q = b.val := e
    exact (show ¬ f.R.Presc b.val by rw [← he]; exact u.1 (he.symm ▸ b.property))
  | ⟨3,_⟩, a, e =>
    let b : {q // q ∈ f.U.cells} := a
    have he : q = b.val := e
    exact (show ¬ f.U.Presc b.val by rw [← he]; exact u.2 (he.symm ▸ b.property))

theorem registered {q : Query} (h : Linked site q) (u : f.Unfixed q) :
    FreeGate (f.register site).gates q := by
  refine (f.register site).free_of_low (linked_low site h) ?_ (covered site f.U f.R h)
  exact ⟨u.1,fun _ hp => by
    obtain ⟨hm, hp'⟩ := (presc site f.U f.R q).mp hp
    exact u.2 hm hp'⟩

theorem registered_shape (h : UpShape f.U) : UpShape (f.register site).U :=
  shape site f.U f.R h

theorem registered_chain (h : f.ChainQueries) : (f.register site).ChainQueries :=
  fun q hq => h q hq.2

theorem registered_clear (old : Gated.Clear f.gates) :
    Gated.Clear (f.register site).gates := by
  intro q sp
  have miss := old q sp
  have avoid : ∀ j (c : (f.gates j).C), (f.gates j).decode q ≠ some c := by
    intro j c e
    obtain ⟨s, he⟩ := gate_exists f.gates j c e
    rw [miss] at he
    contradiction
  cases h : gateAt (f.register site).gates q with
  | none => rfl
  | some s =>
    exfalso
    have dc := gateAt_some _ h
    obtain ⟨j,c⟩ := s
    simp only at dc
    match j, c, dc with
    | ⟨0,_⟩, r, e => exact avoid 0 r e
    | ⟨1,_⟩, r, e => exact avoid 1 r e
    | ⟨2,_⟩, r, e => exact avoid 2 r e
    | ⟨3,_⟩, r, e =>
      let u := extended site f.U f.R
      let cell : {q // q ∈ u.cells} := r
      have eq : q = cell.val := (upper (K := Empty) u (PacketLinks.live site f.U f.R f.pl)).dec_enc q cell e
      have mem : q ∈ u.cells := eq.symm ▸ cell.property
      rcases Finset.mem_union.mp mem with prev | extra
      · obtain ⟨s',found⟩ := f.hit_gate (Or.inr prev)
        rw [miss] at found
        contradiction
      · have plain := (linked_low site (of_pool extra).1).2.2
        exact sp.elim (fun bad => bad plain.1) plain.2.1

theorem key_stages (b : Setup sz) (p : BitVec 128 × BitVec 128) (a c : BitVec 256)
    (h₀ : f.Unfixed (merge p)) (h₁ : f.Unfixed (repeatQ 0 a)) (h₂ : f.Unfixed (repeatQ 1 c)) :
    let r := ((f.register b.site).board b).route
    r.stage (merge p) = .keyStart ∧ r.stage (repeatQ 0 a) = .keyMiddle ∧
    r.stage (repeatQ 1 c) = .keyEnd := by
  let free := FreeGate (f.register b.site).gates
  exact ⟨(key_start free (starts b.site) (finishes b.site) p
      (f.registered b.site (.root p) h₀) a).1,
    (key_middle free (starts b.site) (finishes b.site) a c
      (f.registered b.site (.middle a) h₁)).1,
    key_end free (starts b.site) (finishes b.site) c (f.registered b.site (.last c) h₂)⟩

theorem tip_stages (b : Setup sz) (p : Packet) (ok : Allowed b.site p) (a : BitVec 256)
    (h₀ : f.Unfixed p.query) (h₁ : f.Unfixed (p.repeatQuery a)) :
    let r := ((f.register b.site).board b).route
    r.stage p.query = .tipStart ∧ r.stage (p.repeatQuery a) = .tipEnd :=
  ⟨double_start _ b.site p ok (f.registered b.site (.first p ok) h₀),
    double_end _ b.site p ok a (f.registered b.site (.again p ok a) h₁)⟩

theorem public_mark (b : Setup sz) (p : BitVec 128 × BitVec 128) (a c w : BitVec 256)
    (es mid tail : List (Entry sz)) (one : Recorded mid (merge p) a tail)
    (two : Recorded es (repeatQ 0 a) c mid)
    (h₀ : f.Unfixed (merge p)) (h₁ : f.Unfixed (repeatQ 0 a)) (h₂ : f.Unfixed (repeatQ 1 c))
    (hit : pkRootOf p w = b.pk) :
    (((f.register b.site).board b).route.quote es (repeatQ 1 c)).bid.target w.toFin :=
  ((f.register b.site).board b).route.public_hit (FreeGate (f.register b.site).gates)
    (starts b.site) (finishes b.site) rfl rfl b.pk rfl p a c w es mid tail one two
    (f.registered b.site (.root p) h₀) (f.registered b.site (.middle a) h₁)
    (f.registered b.site (.last c) h₂) hit

theorem tip_mark (b : Setup sz) (p : Packet) (ok : Allowed b.site p) (a w : BitVec 256)
    (es tail : List (Entry sz)) (one : Recorded es p.query a tail)
    (h₀ : f.Unfixed p.query) (h₁ : f.Unfixed (p.repeatQuery a))
    (hit : b.tip es (p.repeatQuery a) = some (projection 119 131 w.toFin)) :
    (((f.register b.site).board b).route.quote es (p.repeatQuery a)).bid.target w.toFin :=
  double_hit (FreeGate (f.register b.site).gates) b.site b.tip b.pk.toNat
    ((f.register b.site).board b).ordinary p ok a w es tail one
    (f.registered b.site (.first p ok) h₀) (f.registered b.site (.again p ok a) h₁) hit

end
end Uniform2754.Compiler.Tape.ReaderService.Four
