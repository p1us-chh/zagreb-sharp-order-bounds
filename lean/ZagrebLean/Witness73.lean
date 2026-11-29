module
public import ZagrebLean.WitnessTools

@[expose] public section
namespace Zagreb.Witness73
open Zagreb.Target

set_option maxRecDepth 20000
set_option maxHeartbeats 1600000

private abbrev es := edges73
private abbrev G := listedGraph es
private def degree (v : Fin 73) := (#[5,5,5,5,5,5,5,5,5,5,5,2,2,2,2,2,2,2,2,2,2,2,
    2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,4,3,3,3,3,
    3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,
    3,3,3,3,3,3,3] : Array (ℕ))[v.val]!

private theorem counts :
    (∀ v, G.degree v=degree v) ∧ size G=107 ∧
    M1 G=700 ∧ M2 G=1026 := by
  have loops := List.all_eq_true.mp
    (by decide +kernel : es.all (fun p => decide (p.1≠p.2))=true)
  obtain ⟨d,m,f,p⟩ := listed_numbers es degree (fun p h => of_decide_eq_true (loops p h))
    (by decide +kernel) (by decide +kernel)
  exact ⟨d,m.trans (by decide +kernel),f.trans (by decide +kernel),p.trans (by decide +kernel)⟩

private def tree0 : Tree 73 where
  root := 0
  parent v := (#[0,11,13,16,18,21,26,28,31,33,36,0,0,1,1,1,2,2,3,3,3,4,
    4,5,5,5,7,7,8,8,8,9,9,10,10,10,0,0,0,38,39,40,41,42,
    43,44,45,46,49,50,51,65,53,39,40,41,42,43,44,45,46,62,63,64,65,52,
    39,66,67,52,66,67,69] : Array (Fin 73))[v.val]!
  rank v := (#[0,2,4,6,8,10,10,8,6,4,2,1,1,3,3,3,5,5,7,7,7,9,
    9,11,11,11,9,9,7,7,7,5,5,3,3,3,1,1,1,2,3,4,5,6,
    7,8,9,10,9,8,7,6,4,3,4,5,6,7,8,9,10,9,8,7,6,5,
    3,4,5,5,4,5,6] : Array (ℕ))[v.val]!

private theorem valid0 : tree0.Valid G := by decide +kernel

private def color (i : Fin 73) : Bool := (#[false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,
    true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,false,true,false,
    true,false,true,false,true,false,true,false,false,true,false,true,false,true,false,true,false,true,false,true,false,true,
    true,false,true,true,false,true,false] : Array (Bool))[i.val]!

private theorem bipartite : IsBipartite G := by
  apply listed_coloring es color
  have ok := List.all_eq_true.mp (by decide +kernel : es.all (fun p => decide (color p.1≠color p.2))=true)
  exact fun p hp => of_decide_eq_true (ok p hp)

theorem sharp : Explicit edges73 (fun H [_] => IsBipartite H) := by
  apply explicit_of_numbers es degree _ counts (tree0.connected valid0)
    (by decide +kernel) ⟨11,by decide +kernel⟩
    ⟨0,by decide +kernel⟩ (by decide +kernel) bipartite

end Zagreb.Witness73
