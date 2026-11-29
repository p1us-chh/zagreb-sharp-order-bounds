module
public import ZagrebLean.Arithmetic
public import ZagrebLean.CountingTools

@[expose] public section
namespace Zagreb
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def profile : Profile :=
  ⟨vCount G 0, vCount G 1, vCount G 2, vCount G 3,
   eCount G 0, eCount G 1, eCount G 2, eCount G 3, eCount G 4, eCount G 5, eCount G 6, eCount G 7, eCount G 8, eCount G 9⟩

theorem row_count (hr : InRange G) (i : Fin 4) (w : Fin 10 → ℕ)
    (h : ∀ j k : Fin 4, (if j=i then 1 else 0) + (if k=i then 1 else 0) = w (pairType j k)) :
    (i.val+2) * vCount G i = ∑ k, eCount G k * w k := by
  classical
  let f := fun v : V => if degreeTag G v=i then 1 else 0
  have hv : ∑ v, G.degree v * f v = (i.val+2) * vCount G i := by
    calc
      _ = ∑ v : V, if degreeTag G v=i then i.val+2 else 0 := by
        apply sum_congr rfl
        intro v _
        by_cases hvi : degreeTag G v=i <;> simp [f,hvi,degree_of_tag G hr v]
      _ = _ := by rw [← sum_filter]; simp [vCount, fiberCount, Nat.mul_comm]
  rw [← hv, ← weighted_incidence]
  exact edge_linear G _ w fun u v _ => h _ _

theorem graphInc (hr : InRange G) : (profile G).Inc := by
  have h0 := row_count G hr 0 ![2,1,1,1,0,0,0,0,0,0] (by decide)
  have h1 := row_count G hr 1 ![0,1,0,0,2,1,1,0,0,0] (by decide)
  have h2 := row_count G hr 2 ![0,0,1,0,0,1,0,2,1,0] (by decide)
  have h3 := row_count G hr 3 ![0,0,0,1,0,0,1,0,1,2] (by decide)
  rw [sum10] at h0 h1 h2 h3
  simp at h0 h1 h2 h3
  rw [Nat.mul_comm (eCount G 0) 2] at h0
  rw [Nat.mul_comm (eCount G 4) 2] at h1
  rw [Nat.mul_comm (eCount G 7) 2] at h2
  rw [Nat.mul_comm (eCount G 9) 2] at h3
  exact ⟨h0,h1,h2,h3⟩

omit [DecidableEq V] in
theorem graphOrder : order G = (profile G).n := by
  have h := vertex_linear G (fun _ => 1) (fun _ => 1) (fun _ => rfl)
  simpa [sum4, order, Profile.n, profile] using h

omit [DecidableEq V] in
theorem graphSize : size G = (profile G).m := by
  have h := edge_linear G (fun _ => 1) (fun _ => 1) (fun _ _ _ => rfl)
  simpa [sum10, size, Profile.m, profile] using h

omit [DecidableEq V] in
theorem graphFirst (hr : InRange G) : M1 G = (profile G).F := by
  have h := vertex_linear G (fun v => G.degree v ^ 2) ![4,9,16,25] (fun v => by
    rw [degree_of_tag G hr v]
    exact (by decide : ∀ k : Fin 4, (k.val+2)^2 = (![4,9,16,25] : Fin 4 → ℕ) k) _)
  simpa [sum4, M1, Profile.F, profile, Nat.mul_comm] using h

omit [DecidableEq V] in
theorem graphSecond (hr : InRange G) : M2 G = (profile G).P := by
  let w : Fin 10 → ℕ := ![4,6,8,10,9,12,15,16,20,25]
  have h := edge_linear G (edgeProd G) w (fun i j _ => by
    change G.degree i * G.degree j = _
    rw [degree_of_tag G hr i, degree_of_tag G hr j]
    exact (by decide : ∀ i j : Fin 4, (i.val+2)*(j.val+2)=w (pairType i j)) _ _)
  simp [sum10, w] at h
  rw [Nat.mul_comm (eCount G 0) 4, Nat.mul_comm (eCount G 1) 6, Nat.mul_comm (eCount G 2) 8, Nat.mul_comm (eCount G 3) 10, Nat.mul_comm (eCount G 4) 9, Nat.mul_comm (eCount G 5) 12, Nat.mul_comm (eCount G 6) 15, Nat.mul_comm (eCount G 7) 16, Nat.mul_comm (eCount G 8) 20, Nat.mul_comm (eCount G 9) 25] at h
  exact h

omit [DecidableEq V] in
theorem graphViolates (hr : InRange G) (hs : StrictCounterexample G) : (profile G).Violates := by
  unfold StrictCounterexample at hs
  rwa [graphOrder G, graphSize G, graphFirst G hr, graphSecond G hr] at hs

end Zagreb
