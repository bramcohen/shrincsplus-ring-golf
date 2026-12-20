import Uniform2754OutsideTripleRepairProbe
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 15000000
set_option maxRecDepth 25000

def scale : ℕ := 2^48

def fee (s : Bool) : ℕ → ℕ
  | 0 => if s then 0 else 190651296916
  | 1 => if s then 94234545142 else 225165757117
  | 2 => if s then 145435161934 else 279349785746
  | 3 => if s then 228683077374 else 366017818332
  | 4 => if s then 306509743111 else 489033286170
  | 5 => if s then 495071957140 else 685959471791
  | 6 => if s then 812592498743 else 996105737650
  | 7 => if s then 644786757383 else 1243663273513
  | 8 => if s then 947608030959 else 1610630311170
  | 9 => if s then 1538627998268 else 2209055982109
  | 10 => if s then 2220024898077 else 3099811214158
  | 11 => if s then 3565926888759 else 4537833527612
  | 12 => if s then 5897831613844 else 6773790544007
  | 13 => if s then 2785866148740 else 7778001043554
  | 14 => if s then 4178164207531 else 9274687391835
  | 15 => if s then 6274797084533 else 11584459381276
  | 16 => if s then 8343671999039 else 14834162047731
  | 17 => if s then 12826383248417 else 19827096486491
  | 18 => if s then 20560148663499 else 27796184931013
  | 19 => if s then 25915054933407 else 38296309736370
  | 20 => if s then 40516341984000 else 54395926763520
  | 21 => if s then 64965759467520 else 80364007587840
  | 22 => if s then 99523787489280 else 120727504158720
  | 23 => if s then 160803575562240 else 189665755791360
  | _ => scale

def active (b : ℕ) (s : Bool) (e : Token) :=
  Hits b e ∧ (s=false ∨ ¬Hits (b-1) e)
instance (b : ℕ) (s : Bool) (e : Token) : Decidable (active b s e) := by unfold active; infer_instance

def keep (b : ℕ) (e : Token) := decide (jump e = b+1)

def due (b : ℕ) (s : Bool) (e : Token) : ℕ :=
  if active b s e then fee (keep b e) (jump e) else 0

theorem done (s : Bool) {b : ℕ} (h : 24 ≤ b) : fee s b = scale := by
  obtain ⟨m,e⟩ := Nat.exists_eq_add_of_le h
  rw [e,Nat.add_comm 24]
  rfl

def step (b : ℕ) (s : Bool) :=
  30 * (tokens.map (due b s)).sum ≤ 2048 * fee s b
instance (b : ℕ) (s : Bool) : Decidable (step b s) := by unfold step;infer_instance

theorem table : ∀ b : Fin 24, ∀ s : Bool, step b.val s := by decide +kernel
theorem initial : 1000000 * fee false 0 ≤ 678 * scale := by decide +kernel

#print axioms table
#print axioms initial
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
