module
public import ZagrebLean.Defs
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FinCases

@[expose] public section
namespace Zagreb
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def endSum (f : V → ℕ) : Sym2 V → ℕ :=
  Sym2.lift ⟨fun u v => f u + f v, fun _ _ => Nat.add_comm _ _⟩

theorem weighted_incidence (f : V → ℕ) :
    ∑ e ∈ G.edgeFinset, endSum f e = ∑ v, G.degree v * f v := by
  classical
  calc
    _ = ∑ e ∈ G.edgeFinset, ∑ v : V, if v ∈ e then f v else 0 := by
      apply sum_congr rfl
      rintro ⟨i,j⟩ he
      have hij : G.Adj i j := by simpa using he
      have hset : univ.filter (fun v : V => v ∈ s(i,j)) = {i,j} := by
        ext v; simp [Sym2.mem_iff]
      rw [← sum_filter, hset, sum_pair hij.ne]
      rfl
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro v _
      rw [← sum_filter, ← G.incidenceFinset_eq_filter, sum_const, nsmul_eq_mul,
        G.card_incidenceFinset_eq_degree]
      rfl

def fiberCount {A B : Type*} [DecidableEq B] (s : Finset A) (tag : A → B) (b : B) :=
  (s.filter fun a => tag a = b).card

theorem sum_by_type {A B : Type*} [Fintype B] [DecidableEq B]
    (s : Finset A) (tag : A → B) (f : B → ℕ) :
    ∑ a ∈ s, f (tag a) = ∑ b, fiberCount s tag b * f b := by
  classical
  calc
    _ = ∑ a ∈ s, ∑ b : B, if tag a = b then f b else 0 := by simp
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro b _
      simp only [← sum_filter, sum_const, nsmul_eq_mul, fiberCount]
      rfl

theorem sum4 (f : Fin 4 → ℕ) : ∑ i, f i = f 0 + f 1 + f 2 + f 3 := by
  simp [Fin.sum_univ_succ, Nat.add_assoc]

theorem sum10 (f : Fin 10 → ℕ) : ∑ i, f i =
    f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
  simp [Fin.sum_univ_succ, Nat.add_assoc]

def degreeTag (v : V) : Fin 4 :=
  if G.degree v = 2 then 0 else if G.degree v = 3 then 1 else if G.degree v = 4 then 2 else 3

omit [DecidableEq V] in
theorem degree_of_tag (hr : InRange G) (v : V) : G.degree v = (degreeTag G v).val + 2 := by
  have := hr.2.1 v
  unfold degreeTag
  split <;> (try split) <;> (try split) <;> simp_all
  omega

def pairType : Fin 4 → Fin 4 → Fin 10 :=
  ![![0,1,2,3], ![1,4,5,6], ![2,5,7,8], ![3,6,8,9]]

def edgeTag : Sym2 V → Fin 10 :=
  Sym2.lift ⟨fun u v => pairType (degreeTag G u) (degreeTag G v),
    fun u v => (by decide : ∀ i j, pairType i j = pairType j i) _ _⟩

def vCount (k : Fin 4) := fiberCount univ (degreeTag G) k
def eCount (k : Fin 10) := fiberCount G.edgeFinset (edgeTag G) k

omit [DecidableEq V] in
theorem edge_linear (f : Sym2 V → ℕ) (w : Fin 10 → ℕ)
    (h : ∀ u v, G.Adj u v → f s(u,v) = w (pairType (degreeTag G u) (degreeTag G v))) :
    ∑ e ∈ G.edgeFinset, f e = ∑ k, eCount G k * w k := by
  unfold eCount
  rw [← sum_by_type G.edgeFinset (edgeTag G) w]
  apply sum_congr rfl
  rintro ⟨u,v⟩ he
  exact h _ _ (by simpa using he)

omit [DecidableEq V] in
theorem vertex_linear (f : V → ℕ) (w : Fin 4 → ℕ)
    (h : ∀ v, f v = w (degreeTag G v)) :
    ∑ v, f v = ∑ k, vCount G k * w k := by
  unfold vCount
  rw [← sum_by_type univ (degreeTag G) w]
  exact sum_congr rfl fun v _ => h v

end Zagreb
