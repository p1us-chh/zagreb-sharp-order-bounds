module
public import ZagrebLean.Defs
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Tactic.FinCases

namespace Zagreb.Sanity
open SimpleGraph

example : size (completeGraph (Fin 4)) = 6 ∧ M1 (completeGraph (Fin 4)) = 36 ∧
    M2 (completeGraph (Fin 4)) = 54 := by decide
example : ¬ StrictCounterexample (completeGraph (Fin 4)) := by
  change ¬ (size _ * M1 _ > order _ * M2 _)
  decide
example : IsBipartite (cycleGraph 4) :=
  ⟨fun v => decide (v.val % 2 = 0), by decide⟩
example : ¬ IsBipartite (cycleGraph 3) := by
  rintro ⟨c,h⟩
  have a := h 0 1 (by decide)
  have b := h 1 2 (by decide)
  have d := h 2 0 (by decide)
  exact (by decide : ∀ i j k : Bool, i ≠ j → j ≠ k → k ≠ i → False) _ _ _ a b d

private abbrev path3 := listedGraph (n := 3) [(0,1),(1,2)]

private theorem invariant {W : Type*} {H : SimpleGraph W} {p : W → Bool}
    (step : ∀ a b, H.Adj a b → p a = p b) {a b} (h : H.Reachable a b) : p a = p b := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => rfl
  | cons e _ ih => exact (step _ _ e).trans ih

example : ¬ IsBridgeless path3 := by
  intro h
  let e := s((0 : Fin 3),1)
  have he : e ∈ path3.edgeFinset := by decide
  have hc := (h e he).preconnected 0 2
  let p := fun v : Fin 3 => decide (v = 0)
  have hs : ∀ a b, (path3.deleteEdges {e}).Adj a b → p a = p b := by decide
  exact Bool.noConfusion (invariant hs hc)

example : ¬ IsBiconnected path3 := by
  intro h
  let S := {u : Fin 3 | u ≠ 1}
  let a : S := ⟨0, by decide⟩
  let b : S := ⟨2, by decide⟩
  have hc := (h.2 1).preconnected a b
  let p := fun v : S => decide (v.val = 0)
  have hn : ∀ i j : Fin 3, i ≠ 1 → j ≠ 1 → path3.Adj i j → False := by decide
  have hs : ∀ i j, (path3.induce S).Adj i j → p i = p j :=
    fun i j h => (hn _ _ i.property j.property h).elim
  exact Bool.noConfusion (invariant hs hc)

end Zagreb.Sanity
