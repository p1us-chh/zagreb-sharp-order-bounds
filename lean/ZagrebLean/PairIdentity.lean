module
public import Mathlib.Tactic.Ring

@[expose] public section
namespace Zagreb

/-- A degree-pair cell with T = 60/i + 60/j, p = ij and its multiplicity. -/
structure Cell where
  T : ℤ
  p : ℤ
  e : ℤ

namespace Cell
def moment (cs : List Cell) (f : Cell → ℤ) : ℤ := (cs.map fun t => t.e*f t).sum

/-- Sum of (T_s - T_t)(p_s - p_t)e_s e_t over distinct cells in list order. -/
def pairs : List Cell → ℤ
  | [] => 0
  | s :: cs => moment cs (fun t => s.e*(s.T-t.T)*(s.p-t.p)) + pairs cs

private theorem cross_sum (s : Cell) (cs : List Cell) :
    moment cs (fun t => s.e*(s.T-t.T)*(s.p-t.p)) =
    s.e*(s.T*s.p*moment cs (fun _ => 1) - s.T*moment cs Cell.p -
      s.p*moment cs Cell.T + moment cs (fun t => t.T*t.p)) := by
  induction cs with
  | nil => simp [moment]
  | cons t cs ih =>
    simp only [moment, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    ring

theorem identity (cs : List Cell) :
    pairs cs = moment cs (fun _ => 1)*moment cs (fun t => t.T*t.p) -
      moment cs Cell.T*moment cs Cell.p := by
  induction cs with
  | nil => simp [pairs,moment]
  | cons s cs ih =>
    rw [pairs,cross_sum,ih]
    simp only [moment,List.map_cons,List.sum_cons]
    ring

end Cell
end Zagreb
