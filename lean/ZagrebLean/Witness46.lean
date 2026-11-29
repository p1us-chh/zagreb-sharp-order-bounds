module
public import ZagrebLean.WitnessTools

@[expose] public section
namespace Zagreb.Witness46
open Zagreb.Target

set_option maxRecDepth 20000
set_option maxHeartbeats 1600000

private abbrev es := edges46
private abbrev G := listedGraph es
private def degree (v : Fin 46) := (#[5,5,5,5,5,5,5,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,
    2,2,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,
    3,3] : Array (ℕ))[v.val]!

private theorem counts :
    (∀ v, G.degree v=degree v) ∧ size G=67 ∧
    M1 G=436 ∧ M2 G=635 := by
  have loops := List.all_eq_true.mp
    (by decide +kernel : es.all (fun p => decide (p.1≠p.2))=true)
  obtain ⟨d,m,f,p⟩ := listed_numbers es degree (fun p h => of_decide_eq_true (loops p h))
    (by decide +kernel) (by decide +kernel)
  exact ⟨d,m.trans (by decide +kernel),f.trans (by decide +kernel),p.trans (by decide +kernel)⟩

private def tree0 : Tree 46 where
  root := 0
  parent v := (#[0,7,9,12,17,19,22,0,0,1,1,1,2,2,3,3,3,5,5,6,6,6,
    0,0,0,45,25,26,27,28,29,32,33,34,25,45,35,36,37,38,39,42,43,44,
    35,24] : Array (Fin 46))[v.val]!
  rank v := (#[0,2,4,6,6,4,2,1,1,3,3,3,5,5,7,7,7,5,5,3,3,3,
    1,1,1,3,4,5,6,7,8,7,6,5,4,3,4,5,6,7,8,7,6,5,
    4,2] : Array (ℕ))[v.val]!

private theorem valid0 : tree0.Valid G := by decide +kernel

theorem sharp : Explicit edges46 (fun _ [_] => True) := by
  apply explicit_of_numbers es degree _ counts (tree0.connected valid0)
    (by decide +kernel) ⟨7,by decide +kernel⟩
    ⟨0,by decide +kernel⟩ (by decide +kernel) True.intro

end Zagreb.Witness46
