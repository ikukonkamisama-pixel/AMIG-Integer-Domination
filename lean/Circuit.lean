import Arms
namespace AMIG.Graph
set_option maxHeartbeats 2000000

def circuit (L : Nat) : Simple where
  edge i j := decide (i ≠ j ∧ rim (L+1) (i+1) (j+1))
  sym i j := by simp only [decide_eq_decide]; unfold rim; omega
  loop i := by simp

theorem circFree (L : Nat) (hl : 5≤L) :
    free (circuit L) 2 2 (List.range L) (List.range L) := by
  intro a b ha hb len p
  have da := List.nodup_range.sublist ha
  have db := List.nodup_range.sublist hb
  match a,b with
  | [i,j], v::w::l =>
    simp at da db
    have e (x : Nat) (hx : x ∈ [i,j]) (y : Nat) (hy : y ∈ v::w::l) :
        rim (L+1) (x+1) (y+1) := (of_decide_eq_true (p x hx y hy)).2
    exact False.elim (noSquare (n:=L+1) (i:=i+1) (j:=j+1) (v:=v+1) (w:=w+1)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (e i (by simp) v (by simp)) (e i (by simp) w (by simp))
      (e j (by simp) v (by simp)) (e j (by simp) w (by simp)))
  | [],_ => simp at len
  | [_],_ => simp at len
  | _::_::_::_,_ => simp at len
  | _,[] => simp
  | _,[_] => simp

theorem circDegree (L i : Nat) (hl : 5≤L) (hi : i<L) :
    deg (circuit L) (List.range L) i < 3 := by
  let Y := (List.range L).filter ((circuit L).edge i)
  have nd : Y.Nodup := List.nodup_range.sublist List.filter_sublist
  have e (j : Nat) (hj : j ∈ Y) : j<L ∧ rim (L+1) (i+1) (j+1) := by
    obtain ⟨a,b⟩ := List.mem_filter.mp hj
    exact ⟨List.mem_range.mp a,(of_decide_eq_true b).2⟩
  change Y.length < 3
  generalize Y = y at *
  match y with
  | [] | [_] | [_,_] => simp
  | v::w::z::l =>
    simp at nd
    obtain ⟨a,b⟩ := e v (by simp)
    obtain ⟨c,d⟩ := e w (by simp)
    obtain ⟨f,g⟩ := e z (by simp)
    exact False.elim (noThree (n:=L+1) (i:=i+1) (v:=v+1) (w:=w+1) (z:=z+1)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) b d g)

def shade (t i : Nat) := if i%4<2 then t/2 else t-t/2

theorem circPair (L t i : Nat) (hl : 5≤L) (hi : i<L)
    (ok : t%2=0 ∨ L%4=0) :
    ∃ u v, u<L ∧ v<L ∧ u≠v ∧ (circuit L).edge i u = true ∧
      (circuit L).edge i v = true ∧ shade t u + shade t v = t := by
  by_cases z : i=0
  · refine ⟨L-1,1,?_,?_,?_,?_,?_,?_⟩ <;> first | omega | (simp [circuit,rim,shade,z] <;> repeat' first | split | omega)
  by_cases w : i+1=L
  · refine ⟨i-1,0,?_,?_,?_,?_,?_,?_⟩ <;> first | omega | (simp [circuit,rim,shade] <;> repeat' first | split | omega)
  refine ⟨i-1,i+1,?_,?_,?_,?_,?_,?_⟩ <;> first | omega | (simp [circuit,rim,shade] <;> repeat' first | split | omega)
end AMIG.Graph
