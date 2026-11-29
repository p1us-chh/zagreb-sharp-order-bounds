module
public import ZagrebLean.WitnessTools
import Mathlib.Tactic.FinCases

@[expose] public section
namespace Zagreb.Witness62
open Zagreb.Target

set_option maxRecDepth 20000
set_option maxHeartbeats 1600000

private abbrev es := edges62
private abbrev G := listedGraph es
private def degree (v : Fin 62) := (#[5,5,5,5,5,5,5,5,2,2,2,2,2,2,2,2,2,2,2,2,2,2,
    2,2,2,2,2,2,4,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,
    3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] : Array (ℕ))[v.val]!

private theorem counts :
    (∀ v, G.degree v=degree v) ∧ size G=91 ∧
    M1 G=588 ∧ M2 G=863 := by
  have loops := List.all_eq_true.mp
    (by decide +kernel : es.all (fun p => decide (p.1≠p.2))=true)
  obtain ⟨d,m,f,p⟩ := listed_numbers es degree (fun p h => of_decide_eq_true (loops p h))
    (by decide +kernel) (by decide +kernel)
  exact ⟨d,m.trans (by decide +kernel),f.trans (by decide +kernel),p.trans (by decide +kernel)⟩

private def tree0 : Tree 62 where
  root := 0
  parent v := (#[0,9,10,13,15,20,23,25,0,0,1,1,1,2,2,3,3,3,5,5,6,6,
    6,7,7,0,0,0,8,28,28,30,31,32,33,34,35,36,37,40,41,42,43,44,
    45,30,28,46,47,48,49,50,51,52,53,56,57,58,59,60,61,46] : Array (Fin 62))[v.val]!
  rank v := (#[0,2,4,6,8,6,4,2,1,1,3,3,3,5,5,7,7,7,7,7,5,5,
    5,3,3,1,1,1,2,3,3,4,5,6,7,8,9,10,11,10,9,8,7,6,
    5,4,3,4,5,6,7,8,9,10,11,10,9,8,7,6,5,4] : Array (ℕ))[v.val]!

private theorem valid0 : tree0.Valid G := by decide +kernel

private def tree1 : Tree 62 where
  root := 55
  parent v := (#[9,29,10,16,19,22,24,26,0,1,1,2,1,3,3,4,4,4,4,5,5,6,
    6,7,7,0,0,7,30,28,45,32,48,49,35,36,37,53,54,55,56,42,43,44,
    45,61,47,31,49,50,34,35,36,54,55,55,55,41,57,43,44,46] : Array (Fin 62))[v.val]!
  rank v := (#[21,19,21,31,29,27,25,23,22,20,20,22,20,32,32,30,30,30,30,28,28,26,
    26,24,24,22,22,24,17,18,16,11,10,9,6,5,4,3,2,1,2,19,18,17,
    16,15,13,12,9,8,7,6,5,2,1,0,1,20,21,18,17,14] : Array (ℕ))[v.val]!

private theorem valid1 : tree1.Valid G := by decide +kernel

private def tree2 : Tree 62 where
  root := 24
  parent v := (#[26,9,11,14,15,18,20,24,28,0,2,1,2,2,2,3,3,3,4,4,5,5,
    5,6,24,7,7,7,29,1,45,30,48,32,50,36,37,53,37,38,39,40,41,42,
    60,61,28,46,47,33,49,50,51,52,38,39,40,56,42,43,59,46] : Array (Fin 62))[v.val]!
  rank v := (#[3,5,7,9,11,13,15,1,8,4,8,6,8,8,8,10,10,10,12,12,14,14,
    14,16,0,2,2,2,7,6,11,12,11,12,15,20,19,18,19,20,21,22,23,24,
    27,10,8,9,10,13,14,15,16,17,20,21,22,23,24,25,26,9] : Array (ℕ))[v.val]!

private theorem valid2 : tree2.Valid G := by decide +kernel

private def tree3 : Tree 62 where
  root := 11
  parent v := (#[8,11,11,14,18,22,23,25,28,0,1,11,1,2,2,4,4,4,5,4,6,6,
    6,7,6,0,7,0,29,1,28,47,31,34,50,34,37,38,39,40,41,57,58,44,
    60,44,28,46,32,50,51,52,36,37,53,54,57,58,59,60,61,46] : Array (Fin 62))[v.val]!
  rank v := (#[5,1,1,3,13,11,9,7,4,6,2,0,2,2,2,14,14,14,12,14,10,10,
    10,8,10,6,8,6,3,2,4,6,7,20,19,20,15,14,13,12,11,10,9,8,
    7,8,4,5,8,19,18,17,16,15,16,17,10,9,8,7,6,5] : Array (ℕ))[v.val]!

private theorem valid3 : tree3.Valid G := by decide +kernel

private def tree4 : Tree 62 where
  root := 1
  parent v := (#[25,1,12,13,17,19,20,24,0,1,2,2,1,2,3,3,4,3,5,4,5,6,
    6,6,6,7,0,7,29,1,28,30,31,32,33,34,35,53,37,38,39,40,41,59,
    43,44,28,31,47,33,34,50,51,52,53,56,57,41,57,58,61,45] : Array (Fin 62))[v.val]!
  rank v := (#[14,0,2,4,6,8,10,12,15,1,3,3,1,3,5,5,7,5,9,7,9,11,
    11,11,11,13,15,13,2,1,3,4,5,6,7,8,9,12,13,14,15,16,17,20,
    21,22,3,5,6,7,8,9,10,11,12,19,18,17,18,19,24,23] : Array (ℕ))[v.val]!

private theorem valid4 : tree4.Valid G := by decide +kernel

private def tree5 : Tree 62 where
  root := 5
  parent v := (#[25,10,13,15,18,5,20,23,0,0,2,2,2,3,3,4,4,4,5,5,5,5,
    5,6,6,7,7,7,8,1,28,30,31,32,33,34,35,36,37,40,41,42,43,44,
    45,30,28,46,47,48,49,50,51,52,53,56,57,58,59,60,61,46] : Array (Fin 62))[v.val]!
  rank v := (#[6,8,6,4,2,0,2,4,7,7,7,7,7,5,5,3,3,3,1,1,1,1,
    1,3,3,5,5,5,8,9,9,10,11,12,13,14,15,16,17,16,15,14,13,12,
    11,10,9,10,11,12,13,14,15,16,17,16,15,14,13,12,11,10] : Array (ℕ))[v.val]!

private theorem valid5 : tree5.Valid G := by decide +kernel

private def trees (j : Fin 6) : Tree 62 :=
  (#[tree0,tree1,tree2,tree3,tree4,tree5] : Array (Tree 62))[j.val]'(by exact j.isLt)

private theorem valid (i : Fin 6) : (trees i).Valid G := by
  fin_cases i
  · exact valid0
  · exact valid1
  · exact valid2
  · exact valid3
  · exact valid4
  · exact valid5

private def edgeOwner (i : Fin es.length) : Fin 6 :=
  (#[2,4,2,3,1,3,2,1,2,0,3,0,0,1,1,2,0,1,3,1,4,0,
    0,0,0,1,2,3,0,0,1,2,2,1,0,2,3,1,0,0,1,5,2,1,
    1,3,2,0,1,0,1,0,2,0,3,0,4,0,1,0,0,0,1,0,1,0,
    3,0,3,0,2,0,2,0,0,4,4,1,2,4,1,1,1,2,0,2,1,2,
    1,1,1] : Array (Fin 6))[i.val]!

private theorem bridgeless : IsBridgeless G := by
  apply listed_bridgeless es trees valid
  intro p hp
  obtain ⟨i,hi⟩ := List.get_of_mem hp
  have cover : ∀ j : Fin es.length, (trees (edgeOwner j)).Avoid (es.get j) := by decide +kernel
  exact ⟨edgeOwner i,hi ▸ cover i⟩

theorem sharp : Explicit edges62 (fun H [_] => IsBridgeless H) := by
  apply explicit_of_numbers es degree _ counts (tree0.connected valid0)
    (by decide +kernel) ⟨8,by decide +kernel⟩
    ⟨0,by decide +kernel⟩ (by decide +kernel) bridgeless

end Zagreb.Witness62
