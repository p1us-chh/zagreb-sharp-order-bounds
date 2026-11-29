module
public import ZagrebLean.Arithmetic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases
public import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.ClearExcept

@[expose] public section
namespace Zagreb.Profile

def Sparse (p : Profile) : Prop := p.e22=0 ∧ p.e44=0 ∧ p.e45=0 ∧ p.e55=0

theorem sparse_of_order {p : Profile} (inc : p.Inc) (pos : p.Violates) (hn : p.n ≤ 93) :
    p.Sparse ∧ 4*p.n4 = p.b+p.c ∧ 30*p.a+5*p.b+14*p.c+48*p.d ≤ 69 := by
  have h := (budget p inc pos).2.2
  have cap : p.W ≤ 69 := by omega
  unfold W at cap
  have zeros : p.Sparse := by
    clear * - cap
    exact ⟨by omega, by omega, by omega, by omega⟩
  refine ⟨zeros, ?_, ?_⟩
  · have h4 := inc.2.2.1
    obtain ⟨_,h44,h45,_⟩ := zeros
    omega
  · clear * - cap
    omega

private theorem sparse_equations {p : Profile} (inc : p.Inc) (pos : p.Violates)
    (sp : p.Sparse) (hd : p.d=0) :
    60*p.n = 42*p.x+40*p.y+50*p.a+45*p.b+35*p.c ∧
    (32*p.a+6*p.b+14*p.c)*p.x + (30*p.a+5*p.b+15*p.c)*p.y +
      (10*p.a*p.b+90*p.a*p.c+40*p.b*p.c) < 2*p.x*p.y := by
  obtain ⟨i2,i3,i4,i5⟩ := inc
  obtain ⟨z1,z2,z3,z4⟩ := sp
  have hn : 60*p.n = 42*p.x+40*p.y+50*p.a+45*p.b+35*p.c := by unfold n; omega
  have hm : p.m = p.x+p.y+p.a+p.b+p.c := by unfold m; omega
  have hf : p.F = 7*p.x+6*p.y+5*p.a+6*p.b+7*p.c := by unfold F; omega
  have he : p.P = 10*p.x+9*p.y+6*p.a+8*p.b+12*p.c := by unfold P; omega
  have hp := Nat.mul_lt_mul_of_pos_left pos (show 0 < 60 by decide)
  change 60*(p.n*p.P) < 60*(p.m*p.F) at hp
  rw [← Nat.mul_assoc 60 p.n,hn,hm,hf,he] at hp
  exact ⟨hn, by nlinarith only [hp]⟩

structure Row where
  a : ℕ
  b : ℕ
  c : ℕ
  X : ℕ
  Y : ℕ
  H : ℕ
  K : ℕ
  bound : ℕ
deriving DecidableEq

def rows : Fin 9 → Row :=
  ![⟨1,0,0,15,16,22,8,46⟩, ⟨0,3,1,15,16,24,10,50⟩,
    ⟨0,2,2,20,20,30,16,62⟩, ⟨0,1,3,25,24,36,22,73⟩,
    ⟨2,0,0,30,32,44,32,87⟩, ⟨1,3,1,30,32,46,36,93⟩,
    ⟨0,6,2,30,32,48,40,97⟩, ⟨1,2,2,35,36,52,48,106⟩,
    ⟨0,5,3,35,36,54,52,110⟩]

set_option maxHeartbeats 1200000 in
private theorem minimum (i : Fin 9) (u v : ℤ) (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hp : (rows i).K < u*v) : (rows i).bound ≤ (rows i).H + 7*u+2*v := by
  by_contra! small
  have cap : ((rows i).bound : ℤ) ≤ (rows i).H+56 :=
    (by decide : ∀ k : Fin 9, ((rows k).bound : ℤ) ≤ (rows k).H+56) i
  have upper : u ≤ 7 := by omega
  interval_cases u <;> fin_cases i <;> norm_num [rows] at hp small <;> omega

set_option maxHeartbeats 2000000 in
theorem row_bound {p : Profile} (inc : p.Inc) (pos : p.Violates) (sp : p.Sparse)
    (hd : p.d=0) (i : Fin 9) (ha : p.a=(rows i).a) (hb : p.b=(rows i).b)
    (hc : p.c=(rows i).c) : (rows i).bound ≤ p.n := by
  obtain ⟨hn,hpos⟩ := sparse_equations inc pos sp hd
  obtain ⟨i2,i3,_,i5⟩ := inc
  obtain ⟨z1,z2,z3,z4⟩ := sp
  rw [ha,hb,hc] at hn hpos
  have constants := (by decide : ∀ j : Fin 9,
    32*(rows j).a+6*(rows j).b+14*(rows j).c=2*(rows j).Y ∧
    30*(rows j).a+5*(rows j).b+15*(rows j).c=2*(rows j).X ∧
    2*(rows j).X*(rows j).Y+
      (10*(rows j).a*(rows j).b+90*(rows j).a*(rows j).c+40*(rows j).b*(rows j).c)=60*(rows j).K ∧
    42*(rows j).X+40*(rows j).Y+50*(rows j).a+45*(rows j).b+35*(rows j).c=60*(rows j).H) i
  obtain ⟨cA,cB,cK,cH⟩ := constants
  rw [cA,cB] at hpos
  have Xlt : (rows i).X < p.x := by
    by_contra! h
    have hm := Nat.mul_le_mul_right p.y (Nat.mul_le_mul_left 2 h)
    omega
  have Ylt : (rows i).Y < p.y := by
    by_contra! h
    have hm := Nat.mul_le_mul_left (2*p.x) h
    rw [show 2*p.x*(rows i).Y = 2*(rows i).Y*p.x by ring] at hm
    omega
  let u : ℤ := ((p.x : ℤ)-(rows i).X)/10
  let v : ℤ := ((p.y : ℤ)-(rows i).Y)/3
  have hx : (p.x : ℤ) = (rows i).X+10*u := by
    unfold u
    clear * - i2 i5 ha hb z1 z3 z4 hd
    fin_cases i <;> norm_num [rows] at ha hb ⊢ <;> omega
  have hy : (p.y : ℤ) = (rows i).Y+3*v := by
    unfold v
    clear * - i3 ha hc hd
    fin_cases i <;> norm_num [rows] at ha hc ⊢ <;> omega
  zify at hpos cK hn cH ⊢
  have prod : (rows i).K < u*v := by
    rw [hx,hy] at hpos
    nlinarith only [hpos,cK]
  have ans := minimum i u v (by omega) (by omega) prod
  omega

end Zagreb.Profile
