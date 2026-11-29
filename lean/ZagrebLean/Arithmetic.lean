module
public import ZagrebLean.PairIdentity
public import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.IntervalCases

@[expose] public section
namespace Zagreb

/-- Vertex counts followed by the upper triangular table in degrees 2,3,4,5. -/
structure Profile where
  n2 : ℕ
  n3 : ℕ
  n4 : ℕ
  n5 : ℕ
  e22 : ℕ
  a : ℕ
  b : ℕ
  x : ℕ
  y : ℕ
  c : ℕ
  d : ℕ
  e44 : ℕ
  e45 : ℕ
  e55 : ℕ

namespace Profile
variable (p : Profile)

def n := p.n2 + p.n3 + p.n4 + p.n5
def m := p.e22 + p.a + p.b + p.x + p.y + p.c + p.d + p.e44 + p.e45 + p.e55
def F := 4 * p.n2 + 9 * p.n3 + 16 * p.n4 + 25 * p.n5
def P := 4 * p.e22 + 6 * p.a + 8 * p.b + 10 * p.x + 9 * p.y + 12 * p.c + 15 * p.d + 16 * p.e44 + 20 * p.e45 + 25 * p.e55
def W := 100 * p.e22 + 30 * p.a + 5 * p.b + 14 * p.c + 48 * p.d + 70 * p.e44 + 143 * p.e45 + 256 * p.e55
def Inc : Prop :=
  2 * p.n2 = 2 * p.e22 + p.a + p.b + p.x ∧
  3 * p.n3 = p.a + 2 * p.y + p.c + p.d ∧
  4 * p.n4 = p.b + p.c + 2 * p.e44 + p.e45 ∧
  5 * p.n5 = p.x + p.d + p.e45 + 2 * p.e55
def Violates : Prop := p.n * p.P < p.m * p.F

private def residual :=
  20 * p.e22 * p.a +
  60 * p.e22 * p.b +
  8 * p.e22 * p.x +
  200 * p.e22 * p.c +
  308 * p.e22 * p.d +
  360 * p.e22 * p.e44 +
  528 * p.e22 * p.e45 +
  756 * p.e22 * p.e55 +
  10 * p.a * p.b +
  2 * p.a * p.x +
  90 * p.a * p.c +
  162 * p.a * p.d +
  200 * p.a * p.e44 +
  322 * p.a * p.e45 +
  494 * p.a * p.e55 +
  1 * p.b * p.x +
  40 * p.b * p.c +
  91 * p.b * p.d +
  120 * p.b * p.e44 +
  216 * p.b * p.e45 +
  357 * p.b * p.e55 +
  2 * p.x * p.d +
  2 * p.x * p.e44 +
  7 * p.x * p.e45 +
  14 * p.x * p.e55 +
  1 * p.y * p.c +
  9 * p.c * p.d +
  20 * p.c * p.e44 +
  64 * p.c * p.e45 +
  143 * p.c * p.e55 +
  2 * p.d * p.e44 +
  25 * p.d * p.e45 +
  80 * p.d * p.e55 +
  12 * p.e44 * p.e45 +
  54 * p.e44 * p.e55 +
  15 * p.e45 * p.e55

def cells : List Cell :=
  [⟨60,4,p.e22⟩, ⟨50,6,p.a⟩, ⟨45,8,p.b⟩, ⟨42,10,p.x⟩, ⟨40,9,p.y⟩, ⟨35,12,p.c⟩, ⟨32,15,p.d⟩, ⟨30,16,p.e44⟩, ⟨27,20,p.e45⟩, ⟨24,25,p.e55⟩]

theorem edge_pair_identity (inc : p.Inc) :
    60*((p.m : ℤ)*p.F - (p.n : ℤ)*p.P) = Cell.pairs p.cells := by
  obtain ⟨i2,i3,i4,i5⟩ := inc
  have hn : 60 * p.n = 60 * p.e22 + 50 * p.a + 45 * p.b + 42 * p.x + 40 * p.y + 35 * p.c + 32 * p.d + 30 * p.e44 + 27 * p.e45 + 24 * p.e55 := by
    unfold n
    omega
  have hf : p.F = 4 * p.e22 + 5 * p.a + 6 * p.b + 7 * p.x + 6 * p.y + 7 * p.c + 8 * p.d + 8 * p.e44 + 9 * p.e45 + 10 * p.e55 := by
    unfold F
    omega
  rw [Cell.identity]
  simp only [Cell.moment,cells,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  zify at hn hf
  unfold m P
  rw [hf]
  push_cast
  linear_combination -(p.e22*4+p.a*6+p.b*8+p.x*10+p.y*9+p.c*12+p.d*15+
    p.e44*16+p.e45*20+p.e55*25 : ℤ) * hn

theorem budget (inc : p.Inc) (pos : p.Violates) :
    0 < p.x ∧ 0 < p.y ∧ 4 * p.W < 3 * p.n := by
  have paired := p.edge_pair_identity inc
  obtain ⟨i2,i3,i4,i5⟩ := inc
  have hn : 60 * p.n = 60 * p.e22 + 50 * p.a + 45 * p.b + 42 * p.x + 40 * p.y + 35 * p.c + 32 * p.d + 30 * p.e44 + 27 * p.e45 + 24 * p.e55 := by
    unfold n
    omega
  have iden : 60 * (p.m * p.F) + p.W * (p.x + p.y) + p.residual =
      60 * (p.n * p.P) + 2 * p.x * p.y := by
    zify
    simp only [cells,Cell.pairs,Cell.moment,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at paired
    unfold W residual
    push_cast
    linear_combination paired
  change p.n * p.P < p.m * p.F at pos
  have lead : p.W * (p.x + p.y) < 2 * p.x * p.y := by omega
  have hx : 0 < p.x := by
    by_contra! h
    have : p.x = 0 := by omega
    simp [this] at lead
  have hy : 0 < p.y := by
    by_contra! h
    have : p.y = 0 := by omega
    simp [this] at lead
  have sq : 4 * p.x * p.y ≤ (p.x + p.y) * (p.x + p.y) := by
    zify
    nlinarith only [sq_nonneg ((p.x : ℤ) - (p.y : ℤ))]
  have hmul : (2*p.W)*(p.x+p.y) < (p.x+p.y)*(p.x+p.y) := by
    calc
      _ = 2*(p.W*(p.x+p.y)) := by ring
      _ < 2*(2*p.x*p.y) := Nat.mul_lt_mul_of_pos_left lead (by decide)
      _ = 4*p.x*p.y := by ring
      _ ≤ _ := sq
  have hsmall := Nat.lt_of_mul_lt_mul_right hmul
  exact ⟨hx,hy,by omega⟩

end Profile
end Zagreb
